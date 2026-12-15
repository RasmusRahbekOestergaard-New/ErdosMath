CC = gcc
CFLAGS = -O3 -march=native -Wall -Wextra
FLAGS = -std=gnu11 -fopenmp
all: a060427

a060427: a060427.c
	$(CC) $(CFLAGS) $(FLAGS) -o $@ $<

portable: a060427.c
	$(CC) -O3 -Wall -Wextra $(FLAGS) -DPORTABLE -o $@ $<

fma: a060427.c
	$(CC) $(CFLAGS) $(FLAGS) -DNO_IFMA -o $@ $<

test: a060427
	python3 test.py ./a060427

clean:
	rm -f a060427 portable fma reference

.PHONY: all clean test

reference: reference.c
	$(CC) -O3 -Wall -Wextra -o $@ $<
