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


const out=x=>x.map(y=>Number(y)/Number(S));
const det=([a,b],[c,d])=>sub(mul(a,d),mul(b,c));
function mode(j){
 const P=new Map(),w=2*j,u=Sn(w);
 for(const d of [11,12,13])for(const sig of [1,-1]){
  const [ea,eb,ba,bb,xy]=raw.get(d);
  const ht=[ldiv(sub(ea,sc(eb,sig)),8),sc(ldiv(xy,4),-sig),sc(ldiv(xy,4),sig),ldiv(add(ba,sc(bb,sig)),2)];
  const z=mul(u,Sn(w*d)),f=[sc(mul(mul(u,u),Cs(w*d)),2),neg(z),z,ldiv(Cs(w*d),2)];
  P.set(d+':'+sig,ht.map((x,i)=>mul(x,f[i])));
 }
 const pe=(d,s)=>P.get(d+':'+s).slice(0,2).reduce(add,cn(0));
 const pb=(d,s)=>P.get(d+':'+s).slice(2).reduce(add,cn(0));
 const dt=f=>[1,-1].map(s=>ldiv(sub(f(13,s),f(11,s)),2));
 const [ep,em]=dt(pe),[bp,bm]=dt(pb),T=[add(ep,em),sub(ep,em)],B=[add(bp,bm),sub(bp,bm)];
 const full0=(k)=>add(pe(12,k),pb(12,k)), C=[sub(full0(1),full0(-1)),add(full0(1),full0(-1))];
 return {T,B,C,P:det(T,B),D:det(C,T)};
}


let T=[cn(0),cn(0)],B=[cn(0),cn(0)],C=[cn(0),cn(0)];
const addV=(v,a,w)=>v.map((x,i)=>add(x,mul(w,a[i])));
for(let j=0;j<=18;j++){
 const a=mode(j),lam=add(cn(4),sc(mul(Sn(j),Sn(j)),4)),w=div(lo(j===0||j===18?2n:4n,36n),lam);
 T=addV(T,a.T,w);B=addV(B,a.B,w);C=addV(C,a.C,w);
}
let p=det(T,B),d=det(C,T);console.log({T:T.map(out),B:B.map(out),C:C.map(out),p:out(p),d:out(d),ints:[p,d].map(a=>a.map(String))});


function isqrt(n){let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
const v=isqrt(2n*S*S), q=sub(cn(3),sc(iv(v,v+1n),2)), pp=[cn(1)];
for(let j=1;j<=N;j++)pp.push(mul(pp[j-1],q));
const den=mul(sc(iv(v,v+1n),4),sub(cn(1),pp[N]));
const cov=h=>div(add(pp[Math.abs(h)],pp[N-Math.abs(h)]),den);
const re=new Map();
for(const h of [11,12,13])for(const sg of [1,-1]){
 const w=cov(h),x=sub(cov(h+1),cov(h-1)),a=sub(sc(w,2),add(cov(h+2),cov(h-2)));
 const [ea,eb,ba,bb,xy]=raw.get(h);
 const hit=[ldiv(sub(ea,sc(eb,sg)),8),sc(ldiv(xy,4),-sg),sc(ldiv(xy,4),sg),ldiv(add(ba,sc(bb,sg)),2)];
 re.set(h+':'+sg, hit.map((b,i)=>mul(b,[a,x,neg(x),w][i])));
}
const pe=(d,s)=>re.get(d+':'+s).slice(0,2).reduce(add,cn(0));
const pb=(d,s)=>re.get(d+':'+s).slice(2).reduce(add,cn(0));
const dd=f=>[1,-1].map(s=>ldiv(sub(f(13,s),f(11,s)),2));
const [e0,e1]=dd(pe),[b0,b1]=dd(pb),t2=[add(e0,e1),sub(e0,e1)],b2=[add(b0,b1),sub(b0,b1)];
const g=sg=>add(pe(12,sg),pb(12,sg)),c2=[sub(g(1),g(-1)),add(g(1),g(-1))];
const p2=det(t2,b2),d2=det(c2,t2);
for(const [u,v] of [...T.map((a,i)=>[a,t2[i]]),...B.map((a,i)=>[a,b2[i]]),...C.map((a,i)=>[a,c2[i]]),[p,p2],[d,d2]])if(u[0]>v[1]||v[0]>u[1])throw Error("independent AP periodic Gaussian covariance mismatch");
if(p[0]<=0n||d[1]>=0n||p2[0]<=0n||d2[1]>=0n)throw Error("restricted signed limiting orientation");
console.log("independent periodic AR Green replay",p2.map(String),d2.map(String));
