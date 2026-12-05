// Node exact replay: localized canonical odd blades and two-anchor clock extrapolation.
let n=0; const ck=x=>{if(!x)throw Error('exact check');n++};
const idx=k=>Array.from({length:k},(_,i)=>i);
function parity(x){let t=0;while(x){t^=(x&1);x>>=1;}return t;}
function B(i,m){let sig=1;for(let j=3*i+2;j>=3*i;j--){sig*=parity(m&((1<<j)-1))?-1:1;m^=1<<j;}return [sig,m];} // multiplied by i in real Clifford notation
for(let m=0;m<512;m++)for(let i=0;i<3;i++){
 const [a,k]=B(i,m),[b,l]=B(i,k);ck(l===m&&-a*b===1);
 for(let j=i+1;j<3;j++){const [c,p]=B(j,m),[d,q]=B(i,p),[e,r]=B(j,k);
  ck(q===r&&c*d===-a*e);}
}
const A=[[1n,2n],[2n,1n],[2n,-2n]];
const mul=(a,b)=>a.map(r=>b[0].map((_,i)=>r.reduce((s,x,k)=>s+x*b[k][i],0n)));
const sm=(a,b,k=1n)=>a.map((r,i)=>r.map((x,j)=>x+k*b[i][j]));
const sc=(a,k)=>a.map(r=>r.map(x=>k*x));
const psd=a=>a[0][0]>=0n&&a[1][1]>=0n&&a[0][0]*a[1][1]>=a[0][1]*a[1][0];
const moment=(x,d)=>idx(2).map(i=>idx(2).map(j=>x.reduce((z,w,k)=>z+A[k][i]*A[k][j]*w**BigInt(d),0n)));
const dot=(v,a)=>v.reduce((s,x,i)=>s+x*v.reduce((z,y,j)=>z+y*a[i][j],0n),0n);
for(let s=0n;s<64n;s++){
 const x=[1n+s%3n,2n+s%7n,3n+s%11n],M=idx(6).map(i=>moment(x,i)),D=sm(sc(M[2],9n),mul(M[1],M[1]),-1n);ck(psd(D));
 for(let i=-3n;i<=3n;i++)for(let j=-3n;j<=3n;j++)if(i||j){
  const v=[i,j],a=dot(v,M[0]),b=dot(v,M[1]);
  for(let r=1;r<=5;r++)ck(dot(v,M[r])*a**BigInt(r-1)>=b**BigInt(r));
 }
}
const x=[1n,2n,3n],M=idx(4).map(i=>moment(x,i));
const D=sm(sc(M[3],81n),mul(mul(M[1],M[1]),M[1]),-1n);
ck(D[0][0]===0n&&D[0][1]===-216n&&D[1][0]===-216n&&D[1][1]===1836n&&!psd(D));
console.log(n + ' exact assertions passed');

