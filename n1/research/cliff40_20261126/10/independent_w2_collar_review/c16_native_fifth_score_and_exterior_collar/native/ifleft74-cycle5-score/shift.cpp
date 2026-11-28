#define main old_main
#include "native48_orbit_shell_fifth_star.cpp"
#undef main
int main(){
 c[0]=I(1);for(int i=1;i<=24;i++)c[i]=c[i-1]/I(4*i*(i+1));
 constexpr int N=16384;array<I,16> z{};
 for(int i=0;i<N;i++){
  I u=I(2*i)/I(N)-I(1),v=I(2*(i+1))/I(N)-I(1);I x(u.a,v.b);
  I rr=root(I(1)-sq(x));
  I p = I(16)*x/I(5), e(1); for(int j=48;j>=1;--j)e=I(1)+e*p/I(j);
  I f=F(I(50)+I(14)*x)[0];I er(0,1e-18);
  z[i/(N/16)]=z[i/(N/16)]+rr*(e+I(-1e-18,1e-18))*(f+er)*sq(f+er)*I(2)/I(N);
 }
 I S{};for(auto a:z)S=S+a;
 cout<<setprecision(22);for(int i=0;i<16;i++){I q=z[i]/S;cout<<i<<","<<q.a<<","<<q.b<<"\n";}
}
