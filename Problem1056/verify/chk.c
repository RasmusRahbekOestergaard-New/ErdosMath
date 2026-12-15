#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){unsigned long long p=strtoull(v[1],0,10),t=strtoull(v[2],0,10),f=1;int n=0;
for(int i=2;i<=p;i++)if(p%i==0&&i<p){puts("not prime");return 0;}else if((unsigned long long)i*i>p)break;
for(unsigned long long m=1;m<p;m++){f=f*m%p;if(f==t)n++;}printf("%llu: %d\n",p,n);}
