#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){uint64_t p=strtoull(v[1],0,10),t=strtoull(v[2],0,10),f=1;int n=0;
for(uint64_t m=1;m<p;m++){f=f*m%p;if(f==t){printf("%llu ",(unsigned long long)m);n++;}}printf("\nn=%d\n",n);}
