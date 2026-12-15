#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){uint64_t p=strtoull(v[1],0,10),f=1;uint8_t*cnt=calloc(p,1);int best=0;
for(uint64_t m=1;m<p;m++){f=f*m%p;if(++cnt[f]>best)best=cnt[f];}printf("p=%llu count=%d\n",(unsigned long long)p,best);}
