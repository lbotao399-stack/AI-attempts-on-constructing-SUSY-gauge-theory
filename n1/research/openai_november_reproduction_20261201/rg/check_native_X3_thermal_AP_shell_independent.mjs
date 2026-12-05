let checks=0;const ck=(b,m)=>{if(!b)throw Error(m);checks++};
const Q=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const inv=q=>q.map((x,j)=>j?-x:x);
for(const a of [[3,4],[5,12],[8,15],[7,24],[20,21]])for(const b of [[3,4],[5,12],[8,15],[7,24],[20,21]])for(let i=1;i<=3;i++){
const [ca,sa]=a,[cb,sb]=b,j=i===3?1:i+1,k=j===3?1:j+1;
const u=[BigInt(ca),0n,0n,0n],v=[BigInt(cb),0n,0n,0n];u[i]=BigInt(sa);v[j]=BigInt(sb);const U=inv(u),V=inv(v);
const loops=[[u,v,U,V],[v,U,V,u],[U,V,u,v],[V,u,v,U]].map(x=>x.reduce(Q)); const sum=q=>loops.reduce((s,v)=>s+v[q],0n);
ck(sum(i)===0n,"left transverse clover");ck(sum(j)===0n,"right transverse clover");ck(sum(k)===8n*BigInt(ca*sa*cb*sb),"longitudinal clover");}
const P=100003n,M=x=>((x%P)+P)%P;const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=M(x*x))if(n&1n)y=M(x*y);return y};const di=(x,y)=>{if(!M(y))throw Error("singular modular sample");return M(x*pow(M(y),P-2n))};
for(const N of [12,18,24,36])for(let path=0;path<6;path++)for(let s=0;s<N;s++){
 const b=Array.from({length:N},(_,t)=>BigInt(1+path+(t+3*path)%11));
 const Z=b.reduce((a,x)=>M(a*x),1n);if(M(Z+1n)===0n)continue;const G=Array(N).fill(0n);let pr=1n;
 for(let r=0;r<N;r++){const j=(s+r)%N;pr=M(pr*b[j]);G[j]=M((s+r>=N?-1n:1n)*di(Z,M(pr*(Z+1n))));}
 for(let t=0;t<N;t++)ck(M(b[t]*G[t]-(t?G[t-1]:-G[N-1]))===(t===s?1n:0n),"time-inhomogeneous exact AP drift product");
}
console.log({checks});
