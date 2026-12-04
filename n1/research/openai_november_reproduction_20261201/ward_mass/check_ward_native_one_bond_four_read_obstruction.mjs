const N=36,S=10n**48n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<45;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=45;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];


const n3=N**3,n4=N**4;
const nodes=Array.from({length:19},(_,i)=>({w:sub(cn(1),Cs(2*i)),sin:Sn(2*i),cos:Cs(2*i),wt:i===0||i===18?1:2,ix:2*i}));
const raw=new Map([11,12,13].map(d=>[d,Array.from({length:5},()=>cn(0))]));
for(let i=0;i<19;i++)for(let j=i;j<19;j++)for(let k=j;k<19;k++){
 const T=[nodes[i],nodes[j],nodes[k]],sq=T.map(o=>mul(o.sin,o.sin)),bsq=sq.reduce(add,cn(0)),a=T.map(t=>t.w).reduce(add,cn(0));
 const p1=T.map(o=>sc(add(cn(1),o.cos),2));
 const xw=p1.reduce(add,cn(0)),yw=p1.map((z,i)=>mul(z,sub(bsq,sq[i]))).reduce(add,cn(0));
 const wt=T.reduce((z,t)=>z*t.wt,1)*(i===k?1:i===j||j===k?3:6);
 for(let f=1;f<72;f+=2){
  const aa=sub(add(a,sub(cn(1),Cs(f))),lo(1n,2n)),b=Sn(f),dd=add(add(mul(aa,aa),mul(b,b)),bsq);
  const inv=div(cn(1),dd),x=mul(aa,inv),y=mul(b,inv);
  for(const [d,z] of raw){
   const ac=mul(x,Cs(f*d)),bs=mul(y,Sn(f*d)),ic=mul(inv,Cs(f*d));
   for(const [l,v] of [mul(ac,xw),mul(bs,xw),mul(ac,yw),mul(bs,yw),mul(ic,yw)].entries())z[l]=add(z[l],sc(v,wt));
  }
 }
}
for(const [d,z] of raw)raw.set(d,z.map(v=>ldiv(v,3*n4)));


const [ea,eb,ba,bb]=raw.get(11);
const eplus=ldiv(sub(ea,eb),8),eminus=ldiv(add(ea,eb),8);
const bplus=ldiv(add(ba,bb),2),bminus=ldiv(sub(ba,bb),2);

if(!(eplus[1]<0n&&eminus[0]>0n&&bplus[0]>0n&&bminus[1]<0n))throw Error("native opposed kernels");
const E=div(eminus,neg(eplus)),B=div(bplus,neg(bminus));
if(E[0]<=lo(3689n,10000n)[1]||E[1]>=lo(3691n,10000n)[0]||B[0]<=lo(6349n,10000n)[1]||B[1]>=lo(6351n,10000n)[0])throw Error("ratio enclosure");
const invgap=z=>div(z,add(cn(1),z)),out=v=>v.map(x=>Number(x)/Number(S));
if(invgap(E)[0]<=lo(269n,1000n)[1]||invgap(B)[0]<=lo(388n,1000n)[1])throw Error("relative errors");
console.log({E:out(E),B:out(B),electricRelFloor:out(invgap(E)),magneticRelFloor:out(invgap(B))});
