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
const ts=Array.from({length:N},(_,i)=>i);
function modeExact(j,eps){
 const a=t=>mul(eps,Cs(2*j*t));
 const cur=ts.map(t=>a(t));
 const da=ts.map(t=>sub(a(t+1),a(t)));
 const b=cur.map(x=>trigSeries(x,1));
 const s=da.map(x=>trigSeries(x,1));
 const e=ts.map(t=>add(s[t],s[(t+N-1)%N]));
 const act=ts.reduce((z,i)=>add(z,add(sc(sub(cn(1),trigSeries(cur[i],0)),4),sub(cn(1),trigSeries(da[i],0)))),cn(0));
 return [e,b,act];
}
function rows(j,eps){
 const [E,B,action]=modeExact(j,eps);
 const P=new Map();
 for(const d of [11,12,13]){
  const [ea,eb,ba,bb,xy]=raw.get(d);
  const factors=[[E,E],[E,B],[B,E],[B,B]].map(([U,V])=>ldiv(ts.reduce((z,t)=>add(z,mul(U[(t+d)%N],V[t])),cn(0)),N));
  for(const sig of [1,-1]){
   const hit=[ldiv(sub(ea,sc(eb,sig)),8),sc(ldiv(xy,4),-sig),sc(ldiv(xy,4),sig),ldiv(add(ba,sc(bb,sig)),2)];
   P.set(d+':'+sig,hit.map((x,i)=>mul(x,factors[i])));
  }
 }
 const pe=(d,s)=>P.get(d+':'+s).slice(0,2).reduce(add,cn(0));
 const pb=(d,s)=>P.get(d+':'+s).slice(2).reduce(add,cn(0));
 const dt=f=>[1,-1].map(s=>ldiv(sub(f(13,s),f(11,s)),2));
 const [ep,em]=dt(pe),[bp,bm]=dt(pb),T=[add(ep,em),sub(ep,em)],M=[add(bp,bm),sub(bp,bm)];
 const full=(s)=>add(pe(12,s),pb(12,s)),C=[sub(full(1),full(-1)),add(full(1),full(-1))];
 return {action,T,M,C,P:det(T,M),D:det(C,T)};
}
function bisect(y){
 let a=0n,b=S/4n;
 const f=x=>modeExact(17,iv(x))[2];
 if(!(f(a)[1]<y[0]&&f(b)[0]>y[1]))throw Error('equal-action root not bracketed');
 for(let k=0;k<115;k++){
  const m=(a+b)/2n,z=f(m);
  if(z[1]<y[0])a=m;else if(z[0]>y[1])b=m;else throw Error('move bisection rounding');
 }
 return iv(a,b);
}
for(const eps of [lo(1n,100n),lo(1n,8n)]){
 const a=rows(1,eps),amp=bisect(a.action),b=rows(17,amp);
 if(!(a.P[1]<0n&&a.D[0]>0n&&b.P[0]>0n&&b.D[0]>0n))throw Error("same action finite signs");
 const cost=a.action;
 console.log({epsilon:out(eps),epsilon17:out(amp),epsilon17Exact:amp.map(String),action:out(cost),P:[out(a.P),out(b.P)],delta:[out(a.D),out(b.D)],exact:[a.P,b.P,a.D,b.D].map(z=>z.map(String))});
}


function makeSea(){
const n4=N**4;
const nodes=Array.from({length:19},(_,i)=>({w:sub(cn(1),Cs(2*i)),sin:mul(Sn(2*i),Sn(2*i)),cos:Cs(2*i),wt:i===0||i===18?1:2}));
const v=Array.from({length:19},()=>[cn(0),cn(0),cn(0)]);
const tf=Array.from({length:18},(_,i)=>[Sn(2*i+1),Cs(2*i+1)]);
const ccx=v.map((_,d)=>tf.map((_,i)=>Cs((2*i+1)*d))), ssx=v.map((_,d)=>tf.map((_,i)=>Sn((2*i+1)*d)));
for(let i=0;i<19;i++)for(let j=0;j<19;j++)for(let k=j;k<19;k++){
 const a=nodes[i],b=nodes[j],c=nodes[k], wsp=add(a.w,add(b.w,c.w)), ssp=add(a.sin,add(b.sin,c.sin)), wt=2*a.wt*b.wt*c.wt*(j===k?1:2);
 for(let f=0;f<18;f++){
  const [s0,c0]=tf[f],q=add(wsp,sub(lo(1n,2n),c0)), inv=div(cn(wt),add(ssp,add(mul(q,q),mul(s0,s0))));
  const aa=mul(mul(inv,q),a.cos),bb=mul(inv,s0),cc=mul(inv,a.sin);
  for(let d=0;d<=18;d++){
   v[d][0]=add(v[d][0],mul(aa,ccx[d][f]));
   v[d][1]=add(v[d][1],mul(bb,ssx[d][f]));
   v[d][2]=add(v[d][2],mul(cc,ccx[d][f]));
  }
 }
}
for(let d=0;d<=18;d++)v[d]=v[d].map(a=>ldiv(a,n4));
function green(d,which){
 let sign=1;while(d>18){d-=36;sign=-sign}while(d<-18){d+=36;sign=-sign}
 const x=v[Math.abs(d)];return sc(which===0?sub(x[0],x[2]):x[1],sign*(which===1?sg(d):1));
}
const z=cn(0),one=cn(1), ici=a=>[a,z], plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])], minus=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])], prod=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const sqr=a=>a[0]>=0n||a[1]<=0n?mul(a,a):iv(0n,max([cd(a[0]**2n,S),cd(a[1]**2n,S)]));
const abs2=a=>add(sqr(a[0]),sqr(a[1]));
const quot=(a,b)=>{let q=abs2(b),n=prod(a,[b[0],neg(b[1])]);return n.map(x=>div(x,q))};

return function pf(j,eps){
 const angles=ts.map(t=>sc(mul(eps,Cs(2*j*t)),2));
 const sin=angles.map(a=>trigSeries(a,1)), omcos=angles.map(a=>sub(one,trigSeries(a,0)));
 const idx=ts.flatMap(i=>[2*i,2*i+1]),n=idx.length;
 const M=idx.map(i=>idx.map(j=>{
   const b=green((i>>1)-(j>>1),(i^j)&1),c=[omcos[i>>1],sc(sin[i>>1],i%2?1:-1)];
   return plus(ici(i===j?one:z),prod(c,ici(b)));
 }));
 let determinant=ici(one);
 for(let i=0;i<n;i++){
   determinant=prod(determinant,M[i][i]);
   for(let j=i+1;j<n;j++){
     const q=quot(M[j][i],M[i][i]);
     for(let k=i+1;k<n;k++)M[j][k]=minus(M[j][k],prod(q,M[i][k]));
   }
 }
 return abs2(determinant);
};
}
const pf=makeSea();
for(const eps of [lo(1n,100n),lo(1n,8n)]){
 const a=rows(1,eps),amp=bisect(a.action),b=rows(17,amp),pa=pf(1,eps),pb=pf(17,amp);
 const sum=add(pa,pb),ratio=div(pb,pa),q=div(pb,sum);
 const w=(l,r)=>l.map((x,i)=>div(add(mul(x,pa),mul(r[i],pb)),sum));
 const [T,M,C]=[w(a.T,b.T),w(a.M,b.M),w(a.C,b.C)];
 const P=det(T,M),D=det(C,T);
 if(P[1]>=0n||D[0]<=0n||ratio[0]<=S||ratio[1]>=lo(102n,100n)[0])throw Error('oriented mixed physical read');
 if(eps[1]<S/50n&&sc(amp,4)[1]>=lo(29n,1000n)[0])throw Error('enlarged admissibility cap');
 console.log({seaA:out(pa),seaB:out(pb),seaB_over_A:out(ratio),B_weight:out(q),p:out(P),delta:out(D),read:[P,D,ratio].map(x=>x.map(String))});
}
