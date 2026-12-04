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

const axes=[0,1,2,3],times=Array.from({length:N},(_,i)=>i);
const s1=lo(40n,401n),c1=lo(399n,401n);
const sin=x=>Math.abs(x)===2?sc(mul(s1,c1),x):sc(s1,x);
const cos=x=>Math.abs(x)===2?sub(sc(mul(c1,c1),2),cn(1)):x===0?cn(1):c1;
function field(vals,average=false){
 const u=new Map(times.map((t,i)=>[t,vals[i]]));
 const tick=t=>u.get((t+N)%N)??0;
 const isLink=(x,i)=>i===1&&x[1]===2&&x[2]===0&&x[3]===0;
 function word(x,dirs){
  x=x.slice();let n=0;
  for(const d of dirs){const i=Math.abs(d)-1;
   if(d<0)x[i]=(x[i]+N-1)%N;
   if(isLink(x,i))n+=(d>0?1:-1)*tick(x[0]);
   if(d>0)x[i]=(x[i]+1)%N;
  }
  return n;
 }
 const E=t=>add(sin(tick(t+1)-tick(t)),sin(tick(t)-tick(t-1))),B=t=>sin(tick(t));
 let action=[0,0], checks=0;
 for(let t=0;t<N;t++)for(const j of [1,2,3,4])for(const k of [35,0,1])for(const l of [35,0,1])
 for(const mu of axes)for(const nu of axes.filter(y=>y>mu)){
  const x=[t,j,k,l],a=1+mu,b=1+nu;
  const w=word(x,[a,b,-a,-b]);if(w)action[Math.abs(w)-1]++;
  const v=[[a,b,-a,-b],[b,-a,-b,a],[-a,-b,a,b],[-b,a,b,-a]].map(ds=>word(x,ds));
  const calc=v.map(sin).reduce(add,cn(0));
  let want=cn(0);
  if(j===2||j===3){
   if(mu===0&&nu===1&&k===0&&l===0)want=E(t);
   if(mu===1&&nu===2&&l===0)want=sc(B(t),k===1?1:k===35?-1:0);
   if(mu===1&&nu===3&&k===0)want=sc(B(t),l===1?1:l===35?-1:0);
  }
  if(calc[1]<want[0]||calc[0]>want[1])throw Error("literal oriented clover support");
  checks++;
 }
 const dif=times.map(t=>Math.abs(tick(t+1)-tick(t)));if(action[0]!==4*vals.filter(x=>x!==0).length+dif.filter(x=>x===1).length||action[1]!==dif.filter(x=>x===2).length)throw Error("action parity");
 const out=x=>x.map(y=>Number(y)/Number(S));
 const P=new Map();
 for(const d of [11,12,13])for(const sig of [1,-1]){
  const [ea,eb,ba,bb,xy]=raw.get(d);
  const hit=[ldiv(sub(ea,sc(eb,sig)),8),sc(ldiv(xy,4),-sig),sc(ldiv(xy,4),sig),ldiv(add(ba,sc(bb,sig)),2)];
  const ov=(o)=>[mul(E(d+o),E(o)),mul(E(d+o),B(o)),mul(B(d+o),E(o)),mul(B(d+o),B(o))];
  const factors=average?Array.from({length:4},(_,j)=>ldiv(Array.from({length:N},(_,o)=>ov(o)[j]).reduce(add,cn(0)),N)):ov(0);
  const v=hit.map((x,i)=>mul(x,factors[i]));P.set(d+':'+sig,v);
  console.log(d,sig,v.map(out));
 }
 const pe=(d,s)=>P.get(d+':'+s).slice(0,2).reduce(add,cn(0));
 const pb=(d,s)=>P.get(d+':'+s).slice(2).reduce(add,cn(0));
 const dt=f=>[1,-1].map(s=>ldiv(sub(f(13,s),f(11,s)),2));
 const [ep,em]=dt(pe),[bp,bm]=dt(pb),tau=[add(ep,em),sub(ep,em)],s=[sub(add(bp,bm),tau[0]),sub(sub(bp,bm),tau[1])];
 const full0=(k)=>add(pe(12,k),pb(12,k)), c=[sub(full0(1),full0(-1)),add(full0(1),full0(-1))];
 const det=([a,b],[c,d])=>sub(mul(a,d),mul(b,c));
 const Num=det(tau,s),Del=det(c,tau);
 console.log({checks,tau:tau.map(out),s:s.map(out),c:c.map(out),Num:Num.map(String),Del:Del.map(String),normNum:out(ldiv(Num,36n**6n)), normDel:out(ldiv(Del,36n**6n)),action});
 return [Num,Del,action,tau,s,c];
}

const prof=[-1,0,-1,1,-1,-1,-1,-1,1,1,1,0,1,1,1,-1,-1,1,1,-1,-1,1,1,1,0,-1,-1,1,0,-1,0,1,0,-1,1,1];
const refl=times.map(x=>prof[(N-x)%N]);
const [Pminus,Dminus,Aminus]=field(prof,true);
const [Pplus,Dplus,Aplus]=field(refl,true);
if(!(Pplus[0]>0n&&Pminus[1]<0n&&Dplus[0]>0n&&Dminus[0]>0n))throw Error('expected reflected all-origin Ward signs');
if(JSON.stringify(Aminus)!==JSON.stringify(Aplus))throw Error("not equal Wilson action");

const det2=([a,b],[c,d])=>sub(mul(a,d),mul(b,c));
const ave=(a,b)=>a.map((x,i)=>ldiv(add(x,b[i]),2));
function orbit(F,G,sign){
 const T=ave(F[3],G[3]),X=ave(F[4],G[4]),C=ave(F[5],G[5]);
 const P0=det2(T,X),D0=det2(C,T);
 const err=(name,x,y)=>{if(x[0]>y[1]||x[1]<y[0])throw Error(name)};
 err("same reflected electric sum",F[3][0],G[3][0]);err("same reflected magnetic sum",F[4][0],G[4][0]);
 for (let i=0;i<2;i++)err("same reflected full center",F[5][i],G[5][i]);
 err("orbit numerator affine replay",P0,ldiv(add(F[0],G[0]),2));err("orbit orientation affine replay",D0,ldiv(add(F[1],G[1]),2));
 if((sign>0?P0[0]<=0n:P0[1]>=0n)||D0[0]<=0n)throw Error("averaged row determinant signs");
 console.log("reflection orbit before determinant",sign, P0.map(String),D0.map(String));
}
orbit(field(prof,true),field(refl,true),-1);
const second=[-1,1,-1,-1,-1,0,-1,-1,-1,1,0,1,-1,-1,1,-1,-1,-1,-1,0,0,-1,-1,-1,1,-1,-1,-1,-1,-1,1,0,1,-1,-1,-1];
const F=field(second,true),G=field(times.map(i=>second[(N-i)%N]),true);
if(JSON.stringify(F[2])!==JSON.stringify(Aminus)||JSON.stringify(G[2])!==JSON.stringify(Aminus))throw Error("unequal action between orbits");
orbit(F,G,1);
const z=[0,0], i0=[0,1];

const u=(a,b=0)=>[a,b], ca=([a,b],[c,d])=>[a+c,b+d], cm=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const mt=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const mx=(A,B)=>mt(A.length,B[0].length,(i,j)=>A[0].reduce((s,x,k)=>ca(s,cm(A[i][k],B[k][j])),z));
const ms=(A,s)=>A.map(r=>r.map(x=>cm(x,s))), ma=(A,B)=>A.map((r,i)=>r.map((x,j)=>ca(x,B[i][j])));
const md=A=>mt(A[0].length,A.length,(i,j)=>u(A[j][i][0],-A[j][i][1]));
const eye=mt(4,4,(i,j)=>u(i===j?1:0)),tr=A=>A.reduce((s,r,i)=>ca(s,r[i]),z);
const sigs=[[[z,u(1)],[u(1),z]],[[z,u(0,-1)],[i0,z]],[[u(1),z],[z,u(-1)]]];
const g=[mt(4,4,(i,j)=>u(Math.abs(i-j)===2?1:0)),...sigs.map(h=>mt(4,4,(i,j)=>(i>>1)===(j>>1)?z:cm(u(0,i<2?1:-1),h[i%2][j%2])))];
let k=0;
for(let a=-3;a<=3;a++)for(let t=-3;t<=3;t++)for(let v=-3;v<=3;v++){
 const L=ma(ms(g[2],u(v)),ms(g[3],u(2*v-a))),v2=v*v+(2*v-a)**2;
 const E=mx(g[0],g[1]),B=ms(mx(g[1],L),u(0,2));
 const G=[ms(eye,u(a)),ms(g[0],u(0,-t)),ms(g[1],u(0,-3)),ms(L,u(0,-1))].reduce(ma);
 for(const s of [-1,1]){
  // Use projector I+s gamma_0, twice the physical projector.
  const D=ma(eye,ms(g[0],u(s)));
  const mm=(A,C)=>tr([D,A,G,md(C)].reduce(mx));
  const zz=[mm(E,E),mm(E,B),mm(B,E),mm(B,B)];
  const w=[u(4*a,4*s*t),u(-8*s*v2),u(8*s*v2),u(16*v2*a,-16*v2*s*t)];
  if(JSON.stringify(zz)!==JSON.stringify(w))throw Error("independent spin EB signs");
  k+=4;
 }
}
console.log(k,'exact spin contraction checks');

const Sf=mx(mx(g[1],g[2]),g[3]);
if(JSON.stringify(mx(Sf,md(Sf)))!==JSON.stringify(eye))throw Error("reflection spin not unitary");
for(let mu=0;mu<4;mu++)if(JSON.stringify(mx(mx(Sf,g[mu]),md(Sf)))!==JSON.stringify(ms(g[mu],u(mu===0?-1:1))))throw Error("reflection spin covariance");
const apwrap=t=>{let k=Math.floor(t/N);return [t-k*N,k%2===0?1:-1];};
const lift=((t)=>{const [j,a]=apwrap(t);const [l,b]=apwrap(-j);return [l,a*b];});
for(let j=-2*N;j<=2*N;j++){
 for(const d of [1,-1]){
  // R shifts time by opposite d in the lifted AP basis, including seam signs.
  const [l,a]=lift(j+d), [r,b]=lift(j),[k,c]=apwrap(r-d);
  if(l!==k||a!==b*c)throw Error("AP reflection seam");
 }
}
