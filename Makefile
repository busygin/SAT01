# Makefile of SAT01 solver for GNU make
#
#   make [QMS=<directory of qualex-ms>]
#   make NO_QMS=1                   # standalone build without qualex-ms or BLAS/LAPACK
#   make sat01qms [BLAS_LIBS=<link line>]
#   make sat01theta [BLAS_LIBS=<link line>]
#
# By default, when the qualex-ms submodule (or QMS=<dir>) is present, SAT01
# takes bool_vector from the combinatorial core of QUALEX-MS (lib/ of
# qualex-ms, which needs no BLAS/LAPACK).  With NO_QMS=1, or automatically when
# the qualex-ms submodule has not been initialized, the core solver and
# converters build against the bundled standalone/bool_vector.{h,cc} with only
# a C++20 compiler and no linear algebra dependencies.
#
# sat01qms links the full QUALEX-MS CPU library and requires both qualex-ms and
# LAPACK/CBLAS (BLAS_LIBS, -lopenblas by default).  sat01theta requires only
# LAPACK/CBLAS and works with or without qualex-ms.  Neither is part of "make".

QMS ?= qualex-ms
NO_QMS ?= 0

ifeq ($(NO_QMS),1)
  USE_QMS = 0
else ifneq ($(wildcard $(QMS)/lib/bool_vector.h),)
  USE_QMS = 1
else ifeq ($(origin QMS),command line)
  ifneq ($(MAKECMDGOALS),clean)
    $(error QUALEX-MS not found in $(QMS))
  endif
  USE_QMS = 0
else
  USE_QMS = 0
endif

ifeq ($(USE_QMS),1)
  BUILD = build
  BV_INC = -I$(QMS)/lib
  BV_HDR = $(QMS)/lib/bool_vector.h
  CORE_LIB = $(BUILD)/qms/libqms_core.a
  QMS_LIB = $(BUILD)/qms/libqms.a
else
  BUILD = build-standalone
  BV_INC = -Istandalone
  BV_HDR = standalone/bool_vector.h
  CORE_LIB = $(BUILD)/bool_vector.o
endif

CXX = g++
CXXFLAGS = -std=gnu++20 -DNDEBUG -Ofast -Wall $(BV_INC)
LINKFLAGS = -s

BLAS_LIBS ?= -lopenblas
SOLVER = $(addprefix $(BUILD)/,sat01_io.o propagation.o pack.o search.o)
EXECUTABLES = sat01 sat012clique factor2sat01 hcp2sat01 factor_out2sol

all: $(EXECUTABLES)

sat01: $(BUILD)/main.o $(SOLVER) $(CORE_LIB)
	$(CXX) $(LINKFLAGS) -o $@ $^

sat012clique: $(BUILD)/sat012clique.o $(SOLVER) $(CORE_LIB)
	$(CXX) $(LINKFLAGS) -o $@ $^

factor2sat01: $(BUILD)/factor2sat01.o $(CORE_LIB)
	$(CXX) $(LINKFLAGS) -o $@ $^

hcp2sat01: $(BUILD)/hcp2sat01.o $(CORE_LIB)
	$(CXX) $(LINKFLAGS) -o $@ $^

factor_out2sol: $(BUILD)/factor_out2sol.o
	$(CXX) $(LINKFLAGS) -o $@ $^

ifeq ($(USE_QMS),1)
sat01qms: $(BUILD)/sat01qms.o $(SOLVER) $(QMS_LIB)
	$(CXX) $(LINKFLAGS) -o $@ $^ $(BLAS_LIBS)
else
sat01qms:
	$(error sat01qms requires QUALEX-MS: run "git submodule update --init" or make QMS=<dir> sat01qms (without NO_QMS=1))
endif

sat01theta: $(BUILD)/sat01theta.o $(BUILD)/theta_refute.o $(SOLVER) $(CORE_LIB)
	$(CXX) $(LINKFLAGS) -o $@ $^ $(BLAS_LIBS)

prime_scan: $(BUILD)/prime_scan.o $(SOLVER) $(CORE_LIB)
	$(CXX) $(LINKFLAGS) -pthread -o $@ $^

$(BUILD)/%.o: %.cpp $(wildcard *.h) $(BV_HDR) | $(BUILD)
	$(CXX) $(CXXFLAGS) -c $< -o $@

ifeq ($(USE_QMS),1)
$(CORE_LIB): $(wildcard $(QMS)/lib/*.cc $(QMS)/lib/*.h)
	$(MAKE) -C $(QMS)/lib core BUILD=$(abspath $(BUILD)/qms)

$(QMS_LIB): $(wildcard $(QMS)/lib/*.cc $(QMS)/lib/*.c $(QMS)/lib/*.h)
	$(MAKE) -C $(QMS)/lib GPU=0 BUILD=$(abspath $(BUILD)/qms)
else
$(BUILD)/bool_vector.o: standalone/bool_vector.cc standalone/bool_vector.h | $(BUILD)
	$(CXX) $(CXXFLAGS) -c $< -o $@
endif

$(BUILD):
	mkdir -p $@

clean:
	rm -rf build build-standalone $(EXECUTABLES) sat01qms sat01theta prime_scan

.PHONY: all clean
