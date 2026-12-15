#!/bin/bash
cd "$(dirname "$0")"
./sfhf 1 3 10000000 20 > super_20plus.txt 2> super.err
./sfhf 2 3 3000000 12 > hyper_12plus.txt 2> hyper.err
echo ALLDONE >> hyper.err
