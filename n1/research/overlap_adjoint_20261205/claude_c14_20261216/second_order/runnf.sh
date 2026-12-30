#!/bin/bash
cd "$(dirname "$0")"
while read o a; do ./guard.sh nf_$o num_f2.py $a; cat nf_$o.out; grep GUARD nf_$o.err; done
