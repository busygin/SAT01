/*****************************************************************************
!!  SAT01 solver: packing of the instance                                   !!
!!  Copyright (c) Stanislav Busygin, 1998-2017. All rights reserved.        !!
!!                                                                          !!
!! This software is distributed AS IS. NO WARRANTY is expressed or implied. !!
!! The author grants a permission for everyone to use and distribute this   !!
!! software free of charge for research and educational purposes.           !!
*****************************************************************************/

#include <bit>
#include <cstdint>
#include <unordered_map>

#include "sat01.h"

using namespace std;

static inline uint64_t mix64(uint64_t x) {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

// merge_twin() merges the twin u into v: v takes the place of u in its
// equations and adds its name, and u becomes false
void Sat01::merge_twin(int v, int u) {
  Variable& var = vars[v];
  Variable& twin = vars[u];
  var.name += '\n';
  var.name += twin.name;
  twin.value = Value::False;
  for(int t = (int)twin.equations.size() - 1; t >= 0; --t) {
    int e = twin.equations[t];
    erase_sorted(equs[e].vars, u);
    insert_sorted(equs[e].vars, v);
    insert_sorted(var.equations, e);
  }
  twin.equations.clear();
}

void Sat01::pack() {
  int n_old = (int)vars.size();
  // Collect true variable names (descending, matching original order) and
  // build a bitmask of currently free variables.
  bool_vector free_mask(n_old);
  for(int v = n_old - 1; v >= 0; --v) {
    if(vars[v].value == Value::True) ones.push_back(vars[v].name);
    else if(vars[v].value == Value::Free) free_mask.put(v);
  }

  // Twin detection in O(n^2 / 64): two free variables u < v are twins iff
  // their foes agree on all free variables (which automatically implies they
  // do not contradict each other, since neither contradicts itself).  Hash the
  // masked foe words so only hash-matching pairs are compared word-by-word.
  int n_words = free_mask.n_words();
  const bool_vector::word* fm = free_mask.words();
  unordered_map<uint64_t, vector<int>> buckets;
  buckets.reserve(n_unassigned * 2 + 16);
  for(int v = n_old - 1; v >= 0; --v) {
    if(vars[v].value != Value::Free) continue;
    const bool_vector::word* fw = vars[v].foes.words();
    uint64_t h = 0;
    for(int w = 0; w < n_words; ++w)
      h = mix64(h ^ (fw[w] & fm[w]));
    buckets[h].push_back(v);  // descending order in each bucket
  }

  for(auto& kv : buckets) {
    vector<int>& b = kv.second;
    if(b.size() < 2) continue;
    // b is descending; for each surviving v (highest first), merge twins u < v
    // in ascending order of u (matching original name concatenation order).
    for(size_t i = 0; i < b.size(); ++i) {
      int v = b[i];
      if(vars[v].value != Value::Free) continue;
      const bool_vector::word* av = vars[v].foes.words();
      for(size_t j = b.size(); j-- > i + 1; ) {
        int u = b[j];
        if(vars[u].value != Value::Free) continue;
        const bool_vector::word* bu = vars[u].foes.words();
        bool same = true;
        for(int w = 0; w < n_words; ++w) {
          if(((av[w] ^ bu[w]) & fm[w]) != 0) { same = false; break; }
        }
        if(same) merge_twin(v, u);
      }
    }
  }

  // Surviving free variables in ascending order -> dense indices 0..k-1
  vector<int> kept;
  kept.reserve(n_unassigned);
  vector<int> new_var(n_old, -1);
  for(int v = 0; v < n_old; ++v) {
    if(vars[v].value == Value::Free) {
      new_var[v] = (int)kept.size();
      kept.push_back(v);
    }
  }
  int k = (int)kept.size();
  n_unassigned = k;

  // Single-pass compaction of foes bitsets: O(n^2 / 64) instead of O(n^3 / 64)
  vector<Variable> new_vars;
  new_vars.reserve(k);
  for(int t = 0; t < k; ++t) {
    Variable& old_v = vars[kept[t]];
    Variable nv(k);
    nv.name = std::move(old_v.name);
    nv.equations = std::move(old_v.equations);
    nv.value = Value::Free;
    nv.orig_id = old_v.orig_id;
    for(int u : old_v.foes.ones()) {
      int nu = new_var[u];
      if(nu >= 0) nv.foes.put(nu);
    }
    new_vars.push_back(std::move(nv));
  }
  vars = std::move(new_vars);

  // Remap surviving equations in place (keeping sorted order since new_var is
  // strictly monotone on kept) and deduplicate via hashing in O(m).
  int m_old = (int)equs.size();
  unordered_map<uint64_t, vector<int>> eq_buckets;
  eq_buckets.reserve(m_old * 2 + 16);
  for(int e = 0; e < m_old; ++e) {
    if(!equs[e].unassigned) continue;
    vector<int>& ev = equs[e].vars;
    size_t dst = 0;
    uint64_t h = 0;
    for(size_t i = 0; i < ev.size(); ++i) {
      int nv = new_var[ev[i]];
      if(nv >= 0) {
        ev[dst++] = nv;
        h = mix64(h ^ (uint64_t)nv);
      }
    }
    ev.resize(dst);
    equs[e].unassigned = (int)dst;
    vector<int>& eb = eq_buckets[h];
    // Drop earlier identical equations (matching original semantics)
    for(int prev : eb) {
      if(equs[prev].unassigned && equs[prev].vars == ev) {
        equs[prev].unassigned = 0;
      }
    }
    eb.push_back(e);
  }

  // Compact surviving equations and rebuild each variable's equation list
  int m = 0;
  for(int e = 0; e < m_old; ++e) {
    if(!equs[e].unassigned) continue;
    if(m < e) equs[m] = std::move(equs[e]);
    ++m;
  }
  equs.resize(m);
  for(Variable& var : vars) var.equations.clear();
  for(int e = 0; e < m; ++e)
    for(int v : equs[e].vars) vars[v].equations.push_back(e);

  if(!quiet) printf("%d variables, %d equations remain\n", n_unassigned, m);
}
