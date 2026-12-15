// Independent full scan for selected known primes, without Wilson symmetry.
// Usage: ./reference prime ...   Inputs must already be known to be prime.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv){
    for(int i=1;i<argc;i++){
        unsigned long num=strtoul(argv[i],NULL,10);
        if(num<2 || num>=(1u<<30))return 1;
        uint32_t p=num, best=0, val=0;
        uint8_t *count=calloc(p,1);
        if(!count)return 2;
        uint64_t f=1;
        for(uint32_t m=1;m<p;m++){
            f=f*m%p;
            if(count[f]==255)return 3;
            uint32_t c=++count[f];
            if(c>best || (c==best && f<val)){best=c;val=f;}
        }
        free(count);
        printf("p=%u count=%u value=%u\n",p,best,val);
        fflush(stdout);
    }
    return 0;
}
