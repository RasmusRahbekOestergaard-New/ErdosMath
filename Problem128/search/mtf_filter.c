/* Read graph6 lines on stdin; print those that are maximal triangle-free
   (every non-adjacent pair has a common neighbour) and twin-free
   (no two vertices have identical neighbourhoods). Input is assumed
   triangle-free (geng -t). n <= 32. */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
int main(void){
  char line[256]; uint32_t adj[32];
  while(fgets(line,sizeof line,stdin)){
    int n=line[0]-63; memset(adj,0,sizeof adj);
    int bit=0; const char*p=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
      int byte=p[bit/6]-63; if(byte>>(5-bit%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} bit++;}
    int ok=1;
    for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++){
      if(adj[i]==adj[j]) ok=0;
      else if(!(adj[i]>>j&1) && !(adj[i]&adj[j])) ok=0;
    }
    if(ok) fputs(line,stdout);
  }
  return 0;
}
