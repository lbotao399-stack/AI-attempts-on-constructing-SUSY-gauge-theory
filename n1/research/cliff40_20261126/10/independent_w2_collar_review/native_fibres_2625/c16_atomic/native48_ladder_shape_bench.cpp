#include <Accelerate/Accelerate.h>
#include <vector>
#include <chrono>
#include <cstdio>
#include <cmath>
double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
int main() {
for(auto sh: std::vector<std::vector<int>>{{1400,1400,1400},{1938,1400,1938},{5185,1400,1938},{5185,1400,5185}}) {
int m=sh[0],n=sh[1],k=sh[2];
std::vector<double>a(m*k),b(k*n),c(m*n);
for(int i=0;i<m*k;++i)a[i]=((i%11)+1)*.000002;
for(int i=0;i<k*n;++i)b[i]=((i%13)+1)*.000002;
double dt=1e9;
for(int it=0;it<3;++it){double t=now();cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,m,n,k,1,a.data(),k,b.data(),n,0,c.data(),n);dt=fmin(dt,now()-t);}
printf("{\"m\":%d,\"n\":%d,\"k\":%d,\"assets_bytes\":%zu,\"best_sec\":%.9g,\"control\":%.17g}\n",m,n,k,8*(a.size()+b.size()+c.size()),dt,c.back());
}
}
