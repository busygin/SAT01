/*****************************************************************************
!!  SAT01 solver: propagation                                               !!
!!  Copyright (c) Stanislav Busygin, 1998-2017. All rights reserved.        !!
!!                                                                          !!
!! This software is distributed AS IS. NO WARRANTY is expressed or implied. !!
!! The author grants a permission for everyone to use and distribute this   !!
!! software free of charge for research and educational purposes.           !!
*****************************************************************************/

// Propagation draws three kinds of conclusions:
//   unit propagation: the foes of a true variable are false, and the last
//     candidate of an equation is true;
//   covering (clique) analysis: a variable contradicting every free variable
//     of an equation is false;
//   contradiction analysis: assuming a variable v true makes its foes false;
//     if an equation is then left with a single free variable u, the foes of u
//     contradict v, if it is left with none, v is false, and a variable
//     covering what it is left with contradicts v.

#include <bit>
#include <cstdint>
#include <string.h>

#include "sat01.h"

using namespace std;

// Flat O(1) test queue replacing std::map<int, vector<int>>: a power-of-2 FIFO
// ring buffer sweeps active variables round-robin so newly discovered foes
// batch up per variable before re-testing, active_vars tracks membership in
// the ring (or the currently processed variable), eq_in is a flat (n x m_words)
// deduplication bitset, and eq_list[v] holds the queued equation indices.
struct Sat01::FastTests {
  int n = 0;
  int m = 0;
  int m_words = 0;
  size_t ring_mask = 0;
  size_t head = 0;
  size_t tail = 0;
  vector<int> ring;
  vector<char> active_vars;
  vector<vector<int>> eq_list;
  vector<uint64_t> eq_in;

  FastTests(int _n, int _m)
    : n(_n), m(_m), m_words((_m + 63) / 64), active_vars(_n, 0),
      eq_list(_n), eq_in((size_t)_n * ((_m + 63) / 64), 0) {
    size_t cap = 1;
    while(cap <= (size_t)_n) cap <<= 1;
    ring.resize(cap);
    ring_mask = cap - 1;
  }

  inline void enqueue_var(int v) {
    if(!active_vars[v]) {
      active_vars[v] = 1;
      ring[tail] = v;
      tail = (tail + 1) & ring_mask;
    }
  }

  inline void push(int v, int e) {
    uint64_t& wd = eq_in[(size_t)v * m_words + ((unsigned)e >> 6)];
    uint64_t bit = uint64_t(1) << ((unsigned)e & 63);
    if(!(wd & bit)) {
      wd |= bit;
      eq_list[v].push_back(e);
      enqueue_var(v);
    }
  }

  inline void push_all(int v, const vector<int>& equs) {
    uint64_t* row = eq_in.data() + (size_t)v * m_words;
    vector<int>& dst = eq_list[v];
    bool added = false;
    for(int e : equs) {
      uint64_t& wd = row[(unsigned)e >> 6];
      uint64_t bit = uint64_t(1) << ((unsigned)e & 63);
      if(!(wd & bit)) {
        wd |= bit;
        dst.push_back(e);
        added = true;
      }
    }
    if(added) enqueue_var(v);
  }

  // Pops next variable from the FIFO ring while keeping active_vars[v] set
  // until clear_var(v) is called, so self-pushes during v's inner loop do not
  // re-enqueue v into the ring.
  inline int pop_var() {
    if(head == tail) return -1;
    int v = ring[head];
    head = (head + 1) & ring_mask;
    return v;
  }

  inline int pop_eq(int v) {
    int e = eq_list[v].back();
    eq_list[v].pop_back();
    eq_in[(size_t)v * m_words + ((unsigned)e >> 6)] &=
      ~(uint64_t(1) << ((unsigned)e & 63));
    return e;
  }

  inline void clear_var(int v) {
    uint64_t* row = eq_in.data() + (size_t)v * m_words;
    for(int e : eq_list[v])
      row[(unsigned)e >> 6] &= ~(uint64_t(1) << ((unsigned)e & 63));
    eq_list[v].clear();
    active_vars[v] = 0;
  }
};

// eliminate_one() eliminates the assigned variable v.  A true v makes its free
// foes false and satisfies its equations.  A false v leaves each of its
// equations with one candidate fewer: an unsatisfied equation left with none
// is a contradiction, one left with a single candidate makes it true, and one
// left with more goes to modified for the covering analysis.  Every variable
// this assigns goes to queue.
Status Sat01::eliminate_one(int v, deque<int>& queue, deque<int>& modified,
                            bool_vector* free_mask) {
  Variable& var = vars[v];
  if(free_mask) free_mask->clear(v);
  if(var.value == Value::True) {
    for(int k : var.foes.ones()) {
      Variable& foe = vars[k];
      if(foe.value == Value::True) {
        last_conflict.clear();
        if(var.orig_id >= 0) last_conflict.push_back(var.orig_id);
        if(foe.orig_id >= 0) last_conflict.push_back(foe.orig_id);
        return Status::contradiction;
      }
      if(foe.value == Value::Free) {
        if(trace) fprintf(trace, "%s is false by unit propagation\n", foe.name.c_str());
        foe.value = Value::False;
        if(free_mask) free_mask->clear(k);
        queue.push_back(k);
      }
    }
    for(int e : var.equations) {
      --equs[e].unassigned;
      equs[e].satisfied = true;
    }
    return Status::open;
  }
  for(int e : var.equations) {
    Equation& equ = equs[e];
    --equ.unassigned;
    if(equ.satisfied) continue;
    if(equ.unassigned == 0) {
      last_conflict.clear();
      for(int u : equ.vars)
        if(vars[u].orig_id >= 0) last_conflict.push_back(vars[u].orig_id);
      return Status::contradiction;
    }
    if(equ.unassigned == 1) {
      // the first variable not false is the last candidate, which must be true
      // (it may be true already, waiting in the queue)
      int last = -1;
      for(int u : equ.vars)
        if(vars[u].value != Value::False) { last = u; break; }
      if(last >= 0) {
        if(vars[last].value == Value::Free) {
          if(trace) fprintf(trace, "%s is true by unit propagation\n", vars[last].name.c_str());
          vars[last].value = Value::True;
          if(free_mask) free_mask->clear(last);
          queue.push_back(last);
        }
        continue;
      }
    }
    if(!equ.modified) {
      equ.modified = true;
      modified.push_back(e);
    }
  }
  return Status::open;
}

// eliminate() eliminates the variables of queue in turn, and what that
// assigns in its turn
Status Sat01::eliminate(deque<int>& queue, deque<int>& modified,
                        bool_vector* free_mask) {
  while(!queue.empty()) {
    Status status = eliminate_one(queue.front(), queue, modified, free_mask);
    if(status != Status::open) return status;
    --n_unassigned;
    queue.pop_front();
  }
  return n_unassigned == 0 ? Status::solved : Status::open;
}

// find_covering_vars() looks at the variables of equation e that are set in
// active_free.  With none or one (single) it says so; otherwise it appends to
// coverings, ascending, the active_free variables contradicting all of them.
Cover Sat01::find_covering_vars(int e, const bool_vector::word* active_free,
                                int n_words, int& single, vector<int>& coverings,
                                vector<const bool_vector::word*>& free_foes) {
  free_foes.clear();
  for(int v : equs[e].vars) {
    if((active_free[(unsigned)v >> 6] >> ((unsigned)v & 63)) & 1ULL) {
      single = v;
      free_foes.push_back(vars[v].foes.words());
    }
  }
  size_t nf = free_foes.size();
  if(nf == 0) return Cover::no_free;
  if(nf == 1) return Cover::one_free;

  if(nf == 2) {
    const bool_vector::word* f0 = free_foes[0];
    const bool_vector::word* f1 = free_foes[1];
    for(int k = 0; k < n_words; ++k) {
      bool_vector::word common = active_free[k] & f0[k] & f1[k];
      for(; common; common &= common - 1)
        coverings.push_back(k * bool_vector::word_bits + countr_zero(common));
    }
  } else if(nf == 3) {
    const bool_vector::word* f0 = free_foes[0];
    const bool_vector::word* f1 = free_foes[1];
    const bool_vector::word* f2 = free_foes[2];
    for(int k = 0; k < n_words; ++k) {
      bool_vector::word common = active_free[k] & f0[k] & f1[k] & f2[k];
      for(; common; common &= common - 1)
        coverings.push_back(k * bool_vector::word_bits + countr_zero(common));
    }
  } else if(nf == 4) {
    const bool_vector::word* f0 = free_foes[0];
    const bool_vector::word* f1 = free_foes[1];
    const bool_vector::word* f2 = free_foes[2];
    const bool_vector::word* f3 = free_foes[3];
    for(int k = 0; k < n_words; ++k) {
      bool_vector::word common = active_free[k] & f0[k] & f1[k] & f2[k] & f3[k];
      for(; common; common &= common - 1)
        coverings.push_back(k * bool_vector::word_bits + countr_zero(common));
    }
  } else {
    // Intersect 4 widely spaced equation variables first to break correlation
    // between adjacent indices and zero out common before scanning the rest.
    size_t i1 = nf - 1;
    size_t i2 = nf >> 1;
    size_t i3 = nf >> 2;
    if(i3 == 0) i3 = 1;
    const bool_vector::word* f0 = free_foes[0];
    const bool_vector::word* f1 = free_foes[i1];
    const bool_vector::word* f2 = free_foes[i2];
    const bool_vector::word* f3 = free_foes[i3];
    for(int k = 0; k < n_words; ++k) {
      bool_vector::word af = active_free[k];
      if(!af) continue;
      bool_vector::word common = af & f0[k] & f1[k] & f2[k] & f3[k];
      for(size_t t = 1; common && t < nf - 1; ++t) common &= free_foes[t][k];
      for(; common; common &= common - 1)
        coverings.push_back(k * bool_vector::word_bits + countr_zero(common));
    }
  }
  return Cover::covered;
}

// cover() runs the covering analysis of equation e: the free variables
// covering it are false, and are eliminated along with what follows, which
// may modify further equations
Status Sat01::cover(int e, deque<int>& queue, deque<int>& modified,
                    bool_vector& free_mask, vector<int>& coverings,
                    vector<const bool_vector::word*>& free_foes) {
  int single;
  coverings.clear();
  switch(find_covering_vars(e, free_mask.words(), free_mask.n_words(),
                            single, coverings, free_foes)) {
    case Cover::no_free:
      return Status::contradiction;
    case Cover::one_free:
      vars[single].value = Value::True;
      free_mask.clear(single);
      queue.push_back(single);
      break;
    case Cover::covered:
      for(int v : coverings) {
        if(trace) fprintf(trace, "%s is false by covering equation %d\n", vars[v].name.c_str(), e + 1);
        vars[v].value = Value::False;
        free_mask.clear(v);
        queue.push_back(v);
      }
  }
  return eliminate(queue, modified, &free_mask);
}

// cover_modified() runs the covering analysis on the equations of modified,
// in turn, until none is left
Status Sat01::cover_modified(deque<int>& queue, deque<int>& modified,
                             bool_vector& free_mask, vector<int>& coverings,
                             vector<const bool_vector::word*>& free_foes) {
  while(!modified.empty()) {
    int e = modified.front();
    modified.pop_front();
    equs[e].modified = false;
    if(!equs[e].unassigned) continue;
    Status status = cover(e, queue, modified, free_mask, coverings, free_foes);
    if(status != Status::open) return status;
  }
  return Status::open;
}

// eliminate_assigned() starts preprocessing: an equation with no variable is a
// contradiction and one with a single variable makes it true, the assigned
// variables are eliminated, and every equation goes through the covering
// analysis, in order and then as long as eliminations modify any
Status Sat01::eliminate_assigned(bool_vector& free_mask) {
  deque<int> queue, modified;
  for(Equation& equ : equs) {
    switch(equ.unassigned) {
      case 0:
        return Status::contradiction;
      case 1: {
        Variable& var = vars[equ.vars[0]];
        if(var.value == Value::False) return Status::contradiction;
        var.value = Value::True;
        break;
      }
      default:
        equ.modified = true;  // keeps eliminate() from queueing it twice
    }
  }
  for(int v = 0; v < (int)vars.size(); ++v) {
    if(vars[v].value == Value::Free) free_mask.put(v);
    else queue.push_back(v);
  }
  Status status = eliminate(queue, modified, &free_mask);
  if(status != Status::open) return status;
  vector<int> coverings;
  vector<const bool_vector::word*> free_foes;
  for(int e = 0; e < (int)equs.size(); ++e) {
    equs[e].modified = false;
    if(!equs[e].unassigned) continue;
    status = cover(e, queue, modified, free_mask, coverings, free_foes);
    if(status != Status::open) return status;
  }
  return cover_modified(queue, modified, free_mask, coverings, free_foes);
}

// init_tests() gives every free variable the equations of its free foes
// for its contradiction analysis, leaving out its own
void Sat01::init_tests(FastTests& tests) {
  vector<char> seen(equs.size(), 0);
  for(int v = 0; v < (int)vars.size(); ++v) {
    Variable& var = vars[v];
    if(var.value != Value::Free) continue;
    for(int e : var.equations) seen[e] = 1;
    for(int k : var.foes.ones()) {
      if(vars[k].value != Value::Free) continue;
      for(int e : vars[k].equations)
        if(!seen[e]) {
          tests.push(v, e);
          seen[e] = 1;
        }
    }
    for(int e : var.equations) seen[e] = 0;
    for(int e : tests.eq_list[v]) seen[e] = 0;
  }
}

// import_modified() passes the equations eliminations have modified on to
// the contradiction analysis: an equation goes to the tests of every free
// variable outside it that contradicts at least half of its free variables.
// Uses bit-parallel fast paths for small equations (sizes 2..5).
void Sat01::import_modified(deque<int>& modified, FastTests& tests,
                            const bool_vector& free_mask) {
  int n_words = free_mask.n_words();
  const bool_vector::word* fm = free_mask.words();
  vector<const bool_vector::word*> free_foes;
  vector<bool_vector::word> eq_mask(n_words, 0);
  while(!modified.empty()) {
    int e = modified.front();
    modified.pop_front();
    Equation& equ = equs[e];
    equ.modified = false;
    if(!equ.unassigned) continue;
    free_foes.clear();
    for(int v : equ.vars) {
      if(vars[v].value == Value::Free) {
        free_foes.push_back(vars[v].foes.words());
        eq_mask[(unsigned)v >> 6] |= uint64_t(1) << ((unsigned)v & 63);
      }
    }
    int nf = (int)free_foes.size();
    if(nf == 0) continue;

    if(nf == 2) {
      // threshold: count >= 1 => f0 | f1
      const bool_vector::word* f0 = free_foes[0];
      const bool_vector::word* f1 = free_foes[1];
      for(int k = 0; k < n_words; ++k) {
        bool_vector::word hit = (fm[k] & ~eq_mask[k]) & (f0[k] | f1[k]);
        for(; hit; hit &= hit - 1)
          tests.push(k * 64 + countr_zero(hit), e);
      }
    } else if(nf == 3) {
      // threshold: count >= 2 => majority(f0, f1, f2)
      const bool_vector::word* f0 = free_foes[0];
      const bool_vector::word* f1 = free_foes[1];
      const bool_vector::word* f2 = free_foes[2];
      for(int k = 0; k < n_words; ++k) {
        bool_vector::word a = f0[k], b = f1[k], c = f2[k];
        bool_vector::word hit = (fm[k] & ~eq_mask[k]) & ((a & b) | (c & (a | b)));
        for(; hit; hit &= hit - 1)
          tests.push(k * 64 + countr_zero(hit), e);
      }
    } else if(nf == 4) {
      // threshold: count >= 2 => at least 2 of (a, b, c, d)
      const bool_vector::word* f0 = free_foes[0];
      const bool_vector::word* f1 = free_foes[1];
      const bool_vector::word* f2 = free_foes[2];
      const bool_vector::word* f3 = free_foes[3];
      for(int k = 0; k < n_words; ++k) {
        bool_vector::word a = f0[k], b = f1[k], c = f2[k], d = f3[k];
        bool_vector::word hit = (fm[k] & ~eq_mask[k]) &
          ((a & b) | (c & d) | ((a | b) & (c | d)));
        for(; hit; hit &= hit - 1)
          tests.push(k * 64 + countr_zero(hit), e);
      }
    } else if(nf == 5) {
      // threshold: count >= 3 => at least 3 of (a, b, c, d, g)
      const bool_vector::word* f0 = free_foes[0];
      const bool_vector::word* f1 = free_foes[1];
      const bool_vector::word* f2 = free_foes[2];
      const bool_vector::word* f3 = free_foes[3];
      const bool_vector::word* f4 = free_foes[4];
      for(int k = 0; k < n_words; ++k) {
        bool_vector::word a = f0[k], b = f1[k], c = f2[k], d = f3[k], g = f4[k];
        // Full adder on (a, b, c) -> (s1, c1), then with (d, g) -> >= 3
        bool_vector::word c1 = (a & b) | (c & (a | b));
        bool_vector::word s1 = a ^ b ^ c;
        bool_vector::word dg_or = d | g;
        bool_vector::word dg_and = d & g;
        bool_vector::word hit = (fm[k] & ~eq_mask[k]) &
          ((c1 & (s1 | dg_or)) | (s1 & dg_and));
        for(; hit; hit &= hit - 1)
          tests.push(k * 64 + countr_zero(hit), e);
      }
    } else {
      int thr = (nf + 1) / 2;  // 2*count >= nf
      for(int k = 0; k < n_words; ++k) {
        bool_vector::word avail = fm[k] & ~eq_mask[k];
        if(!avail) continue;
        int count[bool_vector::word_bits] = {0};
        for(const bool_vector::word* fw : free_foes)
          for(bool_vector::word w = fw[k] & avail; w; w &= w - 1)
            ++count[countr_zero(w)];
        for(bool_vector::word w = avail; w; w &= w - 1) {
          int b = countr_zero(w);
          if(count[b] >= thr) tests.push(k * 64 + b, e);
        }
      }
    }

    for(int v : equ.vars)
      eq_mask[(unsigned)v >> 6] = 0;
  }
}

// propagate() runs the contradiction analysis of each variable with tests to
// make, in increasing order, until none is left.  Assuming a free variable v
// true excludes its free foes via the active_free bitmask (free_mask & ~foes).
Status Sat01::propagate(FastTests& tests, bool_vector& free_mask) {
  int n_words = free_mask.n_words();
  vector<bool_vector::word> active_free(n_words);
  vector<int> coverings;
  vector<const bool_vector::word*> free_foes;
  deque<int> queue, modified;

  int v;
  while((v = tests.pop_var()) >= 0) {
    Variable& var = vars[v];
    if(var.value != Value::Free) {
      tests.clear_var(v);
      continue;
    }
    const bool_vector::word* fm = free_mask.words();
    const bool_vector::word* vf = var.foes.words();
    for(int w = 0; w < n_words; ++w) active_free[w] = fm[w] & ~vf[w];

    bool eliminated = false;
    while(!tests.eq_list[v].empty() && !eliminated) {
      int e = tests.pop_eq(v);
      if(!equs[e].unassigned) continue;
      int single;
      coverings.clear();
      switch(find_covering_vars(e, active_free.data(), n_words,
                                single, coverings, free_foes)) {
        case Cover::one_free: {
          const bool_vector::word* sf = vars[single].foes.words();
          for(int w = 0; w < n_words; ++w) {
            // foes of single that are active_free (i.e. free and new to v)
            bool_vector::word fresh = sf[w] & active_free[w];
            if(!fresh) continue;
            active_free[w] &= ~fresh;
            var.foes.words()[w] |= fresh;
            for(; fresh; fresh &= fresh - 1) {
              int k = w * bool_vector::word_bits + countr_zero(fresh);
              Variable& foe = vars[k];
              if(trace) fprintf(trace, "%s contradicts %s because of equation %d\n",
                                var.name.c_str(), foe.name.c_str(), e + 1);
              foe.foes.put(v);
              tests.push_all(v, foe.equations);
              tests.push_all(k, var.equations);
            }
          }
          break;
        }
        case Cover::no_free: {
          if(trace) fprintf(trace, "%s is false because of equation %d\n", var.name.c_str(), e + 1);
          tests.clear_var(v);
          var.value = Value::False;
          free_mask.clear(v);
          queue.push_back(v);
          Status status = eliminate(queue, modified, &free_mask);
          if(status != Status::open) return status;
          import_modified(modified, tests, free_mask);
          eliminated = true;
          break;
        }
        case Cover::covered:
          for(int k : coverings) {
            Variable& foe = vars[k];
            if(trace) fprintf(trace, "%s contradicts %s because of equation %d\n",
                              var.name.c_str(), foe.name.c_str(), e + 1);
            var.foes.put(k);
            foe.foes.put(v);
            active_free[(unsigned)k >> 6] &= ~(uint64_t(1) << ((unsigned)k & 63));
            tests.push_all(v, foe.equations);
            tests.push_all(k, var.equations);
          }
      }
    }
    if(!eliminated) tests.clear_var(v);
  }
  return Status::open;
}

Status Sat01::light_preprocess() {
  puts("Eliminating assigned variables ...");
  bool_vector free_mask((int)vars.size());
  Status status = eliminate_assigned(free_mask);
  if(status != Status::open) return status;
  pack();
  return Status::open;
}

Status Sat01::preprocess() {
  puts("Preprocessing ...");
  bool_vector free_mask((int)vars.size());
  Status status = eliminate_assigned(free_mask);
  if(status != Status::open) return status;
  FastTests tests((int)vars.size(), (int)equs.size());
  init_tests(tests);
  status = propagate(tests, free_mask);
  if(status != Status::open) return status;
  pack();
  return Status::open;
}

Status Sat01::assign(int v, Value value) {
  int n = (int)vars.size();
  bool_vector free_mask(n);
  for(int i = 0; i < n; ++i)
    if(vars[i].value == Value::Free) free_mask.put(i);
  deque<int> queue(1, v), modified;
  vars[v].value = value;
  free_mask.clear(v);
  Status status = eliminate(queue, modified, &free_mask);
  if(status != Status::open) return status;
  FastTests tests(n, (int)equs.size());
  import_modified(modified, tests, free_mask);
  status = propagate(tests, free_mask);
  if(status != Status::open) return status;
  pack();
  return Status::open;
}
