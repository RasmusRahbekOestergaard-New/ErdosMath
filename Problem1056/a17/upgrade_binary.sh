#!/bin/bash
# If ../wilson/a060427.c is newer than the binary, build it under a temporary name, self-test it on a(15) and a(16),
# and only then swap it in. The running block keeps the old binary (its file stays open); the next block uses the new one.
cd "$(dirname "$0")/../wilson" || exit 0
[ a060427.c -nt a060427 ] || exit 0
gcc -O3 -march=native -Wall -Wextra -std=gnu11 -fopenmp a060427.c -o a060427.new 2>/dev/null || { rm -f a060427.new; echo "upgrade: build failed, keeping old binary"; exit 0; }
./a060427.new 34614960 34614962 16 2>/dev/null | grep -q "p=34614961 count=16 value=33919633" &&
./a060427.new 169916010 169916012 17 2>/dev/null | grep -q "p=169916011 count=17 value=140320727" ||
  { rm -f a060427.new; echo "upgrade: self-test failed, keeping old binary"; exit 0; }
mv -f a060427.new a060427 && echo "upgrade: new binary installed"
