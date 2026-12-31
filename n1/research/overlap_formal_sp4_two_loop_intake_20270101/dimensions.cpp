#define main original_main
#include "symplectic.cpp"
#undef main
int main(){
 char n[]="4",w[]="6",b[]="99",seed[]="1",prog[]="sp4_dims";
 char *argv[]={prog,n,w,w,b,b,seed,nullptr};
 if(original_main(7,argv)) return 1;
 for(int l=0;l<=6;++l){
   long e=0;
   printf("b=%d: ",l);
   for(int r=0;r<=12;++r){ size_t h=highest(r,l); if(h) printf("r%d=%zu ",r,h); e+=(r&1)?-static_cast<long>(h):static_cast<long>(h); }
   printf("Euler=%ld\n",e);
 }
}
