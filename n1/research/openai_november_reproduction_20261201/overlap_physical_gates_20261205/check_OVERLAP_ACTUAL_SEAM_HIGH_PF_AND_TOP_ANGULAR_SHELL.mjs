const P=1009,md=x=>((x%P)+P)%P;let n=0;const ck=x=>{if(!x)throw Error("check "+n);n++};
function inv(x){let r=1,b=P-2;while(b){if(b&1)r=md(r*x);x=md(x*x);b>>=1}return r}
const dot=(x,y)=>md(x[0]*y[0]+x[1]*y[1]);
for(let N=4;N<=50;N+=2)for(let seed=1;seed<=19;seed++){
 const z=md(seed+7),d=md(1+z*z);if(!d)continue;
 const c=md((1-z*z)*inv(d)),s=md(2*z*inv(d));ck(md(c*c+s*s)===1);
 const A=Array.from({length:N},(_,i)=>[md(seed*17+i*7),md(seed*3+i*i)]);
 const K=Array.from({length:N/2},(_,n)=>n?md(seed*n+7*n*n):0);
 K[0]=md(-2*K.slice(1).reduce((s,x)=>s+x,0));
 let q=0,r=0;
 for(let n0=1-N/2;n0<N/2;n0++){
 let crosses=0;
 for(let t=0;t<N;t++){
  const u=t+n0,w=u<0?-1:u>=N?1:0,y=(u+N)%N,v=A[y],x=A[t];
  if(w)crosses++;
  const tv=w?[md(c*v[0]-w*s*v[1]),md(w*s*v[0]+c*v[1])]:v;
  const dv=[md(x[0]-tv[0]),md(x[1]-tv[1])];
  q=md(q+K[Math.abs(n0)]*dot(x,tv));r=md(r+K[Math.abs(n0)]*dot(dv,dv));
 }
 ck(crosses===Math.abs(n0));
 }
 ck(md(2*q+r)===0);
}
if(typeof console!=="undefined")console.log(n+" exact assertions");n