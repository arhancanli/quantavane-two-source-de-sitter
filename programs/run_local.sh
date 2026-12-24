#!/bin/sh
# usage: sh run_local.sh c i m
c++ -std=c++11 -O2 -ffp-contract=off -o boxes boxes.cpp && ./boxes cover "$1" "$2" "$3" | tee "out_$1_$2_$3.txt" | grep -v "^ROOT"
