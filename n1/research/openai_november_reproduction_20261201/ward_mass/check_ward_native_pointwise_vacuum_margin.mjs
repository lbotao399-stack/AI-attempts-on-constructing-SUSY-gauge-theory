// Standalone native N36 real bare-mass four-link raw signed Ward intervals.
const mnum=BigInt(process.argv[2]),mden=BigInt(process.argv[3]),mnumHi=BigInt(process.argv[4]),mdenHi=BigInt(process.argv[5]);
if(mdenHi<=0n||mnum*mdenHi>mnumHi*mden)throw Error('mass interval order');
if(mden<=0n||2n*mnum < -mden || 2n*mnum > mden)throw Error('mass outside verified free-branch form');
const N=36,S=10n**85n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],t=a[1]*b[1],m0=p<q?p:q,m1=r<t?r:t,M0=p>q?p:q,M1=r>t?r:t;return iv(fd(m0<m1?m0:m1,S),cd(M0>M1?M0:M1,S));};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<96;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);
const tset=Array.from({length:27},(_,j)=>j-13),xset=[-1,0,1];
let kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:4},zero)])));
let neutral=Object.fromEntries([11,12,13].map(t=>[t,Array.from({length:5},zero)]));
const nodes=Array.from({length:19},(_,n)=>[Cs(2*n),Sn(2*n),n===0||n===18?1:2]);
for(const [c1,s1,w1] of nodes)for(const [c2,s2,w2] of nodes)for(const [c3,s3,w3] of nodes){
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), cm=add(add(c1,c2),c3);
 const w=sub(iv(lo(4n*mden+mnum,mden)[0],lo(4n*mdenHi+mnumHi,mdenHi)[1]),cm);
 const a=sub(w,cn(1)), aa=mul(a,a), den=add(cn(2),div(add(add(iv(aa[0]<0n?0n:aa[0],aa[1]),s12),st),w));
 const R=N/2, ratio=Array.from({length:R+1},zero);
 for(let k=R-1;k>=1;k--)ratio[k]=div(cn(1),sub(den,ratio[k+1]));
 const gh=[div(div(cn(1),w),sub(den,sc(ratio[1],2)))];
 for(let k=1;k<=R;k++)gh.push(mul(gh[k-1],ratio[k]));
 const aa0=div(sub(mul(a,add(w,cn(1))),add(s12,st)),sc(w,2)),h0=div(cn(1),sc(w,2));
 const wt=w1*w2*w3;
 for(const t of tset){
  const k=Math.abs(t),y=gh[k],a=k?mul(aa0,y):add(mul(aa0,y),h0);
  const b=k?sc(ldiv(mul(gh[k-1],sub(cn(1),mul(ratio[k],ratio[k+1]))),2),t<0?-1:1):zero(),f=mul(s12,y);
  for(const x of xset){let k=kern[[t,x]];const cos=x===0?cn(1):c1;
   k[0]=add(k[0],sc(mul(add(a,b),cos),wt));
   k[1]=add(k[1],sc(mul(sub(a,b),cos),wt));
   k[2]=add(k[2],sc(f,x*wt)); k[3]=add(k[3],sc(mul(mul(st,y),cos),wt));
  }
  if(t>=11){const np=sc(add(cn(1),c1),2), mr=mul(np,st);
   for(const [i,v] of [mul(sub(a,b),np),mul(add(a,b),mr),mul(sub(a,b),mr),mul(add(a,b),np),mul(y,mr)].entries())neutral[t][i]=add(neutral[t][i],sc(v,wt));
  }
 }
}

const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1],[6,0],[6,1]];
const inv=(a,b)=>{const [t,x]=a,[s,y]=b; const [gp,gm,g1]=kern[[t-s,x-y]].map(e=>ldiv(e,36**3));return [[gp,g1],[g1,gm]]};
const dim=24;
const I=i=>[Math.floor(i/3),0,i%3];
const eta=j=>j%2?-1:1;
const delta=lo(1n,10n**17n)[1];
const vctr=lo(40n,401n);
const field=(a,b,box=true)=>[a,b].map(x=>[0,1,2].map(j=>{const base=x===j?vctr:zero();return box?[base[0]-delta,base[1]+delta]:base;}));
const sqnorm=p=>p.map(x=>mul(x,x)).reduce(add);
const prep=p=>({p,r:sqnorm(p),s:sqrt(sub(cn(1),sqnorm(p)))});
const rot=(u,c,d,v)=>{
 const {p,r,s}=u;
 let m=sc(sub(mul(p[c],p[d]),c===d?r:zero()),2);
 if(c!==d){const a=3-c-d;m=add(m,sc(mul(s,p[a]),(c===(a+2)%3?1:-1)*v*2));}
 return m;
};
const sum=(n,f)=>Array.from({length:n},(_,i)=>f(i)).reduce(add,zero());
const transverse=(a,b)=>{const [t,x]=a,[s,y]=b;return ldiv(kern[[t-s,x-y]][3],36**3);};
const tv=(axes,mag,i,u,c,j,w,d)=>{
 const b=j^1;
 const row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 return mul(neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2)),rot(axes[j>>1],c,d,j%2?1:-1));
};

const cases=[
 [11,-1,10,0,0,1],[11,1,12,0,0,1],[11,0,11,1,1,1],
 [12,0,12,0,1,-1],[12,-1,11,1,0,1],
 [13,-1,12,0,0,-1]
];
const kinds=["EE","EB","BE","BB"];


const has=(t,mag,pulses)=>{
 const mod=t=>((t%36)+36)%36;
 return pulses.filter(p=>mag?mod(t)===p:mod(t+1)===p||mod(t-1)===p);
};
for(const lag of [11,12,13])for(let t=0;t<36;t++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const from=has(t,a,[0,5,6,11]),to=has(t+lag,b,[0,5,6,11]);
 for(const p of from)for(const q of to)if(p===5||q===5||p===6||q===6)throw Error('source support sees spectator');
}

const one=cn(1), z=zero(); let b,a,fv; const plus=x=>x.reduce(add,zero());

const grp=i=>i<6?0:i<12?1:2;
const sets=[Array.from({length:6},(_,i)=>i),Array.from({length:6},(_,i)=>i+6),Array.from({length:12},(_,i)=>i+12)];
const ord=Array.from({length:24},(_,i)=>i),dot=(a,b)=>a.reduce((z,v,i)=>add(z,mul(v,b[i])),zero());
const mv=(A,b)=>A.map(r=>dot(r,b));
const vadd=(a,b)=>a.map((v,i)=>add(v,b[i]));
const badAbs=a=>max(a.map(x=>x<0n?-x:x));
let pivotMin=S, Hsup=0n;
function factor(A,isCross){
 const n=A.length,B=A.map(r=>r.slice()),es=[],ps=[];
 let det=one,debt=zero();
 for(let i=0;i<n;i++){
   const d=B[i][i];if(d[0]<=0n)throw Error("interval pivot cannot certify "+i+","+d.map(q=>Number(q)/Number(S)));
   if(d[0]<pivotMin)pivotMin=d[0];
   if(isCross){
    const inc=sub(d,one);debt=add(add(debt,inc),mul(debt,inc));
   }
   det=mul(det,d);const w=div(one,d);ps.push(w);const e=Array.from({length:n},zero);
   for(let j=i+1;j<n;j++){
     const q=mul(B[j][i],w);e[j]=q;
     for(let k=i+1;k<n;k++)B[j][k]=sub(B[j][k],mul(q,B[i][k]));
   }
   es.push(e);
 }
 function solve(y){
  const x=y.slice();
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)x[j]=sub(x[j],mul(es[i][j],x[i]));
  for(let i=n-1;i>=0;i--){let u=x[i];for(let j=i+1;j<n;j++)u=sub(u,mul(B[i][j],x[j]));x[i]=mul(ps[i],u);}
  return x;
 }
 return {solve,det,debt};
}
function read(x,u,spec5,spec6){
 const axes=[prep(u),prep(fv),prep(spec5),prep(spec6)], color=sum(3,k=>mul(u[k],fv[k]));
 const Q=ord.map(i=>{const [av,h,c]=I(i);return ord.map(j=>{const [bv,w,d]=I(j);return add(cn(i===j?1:0),add(tv(axes,0,site[av],0,c,bv,w,d),sc(tv(axes,0,site[av],1,c,bv,w,d),eta(av))));});});
 const diag=sets.map(J=>factor(J.map(i=>J.map(j=>Q[i][j])),false));
 function applyLocal(v){
  return diag.flatMap((g,h)=>g.solve(sets[h].map(i=>v[i])));
 }
 const Ht=ord.map(j=>{
  const g=grp(j),x=applyLocal(ord.map(i=>grp(i)===g?zero():Q[i][j]));
  return x.map((v,i)=>grp(i)===g?zero():v);
 });
 const H=ord.map(i=>ord.map(j=>Ht[j][i]));
 for(const r of H){const w=r.reduce((p,q)=>p+badAbs(q),0n);if(w>Hsup)Hsup=w;}
 const M=H.map((r,i)=>r.map((v,j)=>i===j?one:v)),fact=factor(M,true), dloc=diag.reduce((a,p)=>mul(a,p.det),one);
 const d0=mul(dloc,ldiv(mul(x,b),8*36*(36**3)));
 const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
 cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(ju=>{
   const sr=R?ju:1-ju,sig=ju===0?1:-1, sl=L?ju:1-ju,nu=neutral[lag];
   const bUn=ord.map(j=>{
    const [av,w,c]=I(j);
    const row=h=>sum(2,y=>R?sc(transverse(site[av],[r,y]),h===1-sr?-2:0):sc(inv(site[av],[r,y])[h][sr],ju?-1:1));
    return mul(u[c],add(row(0),sc(row(1),eta(av))));
   });
   const tUn=ord.map(j=>{const [bv,w,d]=I(j);return sc(sum(2,y=>sum(3,c=>mul(fv[c],tv(axes,L,[s,y],sl,c,bv,w,d)))),L?1:sig);});
   const bb=applyLocal(bUn),b0=bb.map((v,j)=>grp(j)===0?v:zero()),b1=bb.map((v,j)=>grp(j)!==0?v:zero());
   const t0=tUn.map((v,j)=>grp(j)===1?v:zero()),t1=tUn.map((v,j)=>grp(j)!==1?v:zero());
   const free=mul(color,ldiv(L===R?sc(nu[L?(ju===0?1:2):(ju===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   const hb0=mv(H,b0),hb1=mv(H,b1),hhb0=mv(H,hb0),hhb1=mv(H,hb1);
   const q1=sub(add(dot(t1,b0),dot(t0,b1)),dot(t0,hb0));
   const q2=add(sub(sub(dot(t1,b1),dot(t1,hb0)),dot(t0,hb1)),dot(t0,hhb0));
   const hhhSc=mv(H,mv(H,mv(H,fact.solve(bb))));
   const q3=sub(add(sub(dot(t1,hhb0),dot(t1,hb1)),add(dot(t0,hhb1),dot(t1,hhb1))),dot(tUn,hhhSc));
   const rw=mul(d0,sub(mul(fact.debt,sub(sub(free,q1),q2)),mul(fact.det,q3)));
   rows[lag][ju][2*L+R]=add(rows[lag][ju][2*L+R],sc(rw,sgn));
 }));
 const ef=(t,u)=>add(...rows[t][u].slice(0,2)),bf=(t,u)=>add(...rows[t][u].slice(2));
 return [...[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2)),...[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2)),...rows[12].map(plus),mul(dloc,fact.det)];
}

const I8=Array.from({length:8},(_,i)=>i), g=i=>i<2?0:i<4?1:2;
const coef=(av,bv)=>{
 const f=(i,j)=>{const row=inv(site[av],site[bv^1])[i];return neg(ldiv(add(row[j],sc(row[1-j],eta(bv))),2));};
 return add(f(0,0),sc(f(1,0),eta(av)));
};
const C8=I8.map(i=>I8.map(j=>coef(i,j))), rows=C8.map((r,i)=>{
 let t=0n,u=0n;for(let j=0;j<8;j++){const z=badAbs(r[j]);if(g(i)===g(j))t+=z;else u+=z;}
 return [t,u];
});
const normColor=add(one,sqrt(cn(3)));
const qmax=rows.reduce((a,[q,_])=>q>a?q:a,0n), hmax=rows.reduce((a,[_,h])=>h>a?h:a,0n);
const alpha=mul(normColor,iv(0n,qmax));
const hh=div(mul(normColor,iv(0n,hmax)),sub(one,alpha));

if(alpha[1]*1000000n>=168031n*S||hh[1]*1000000n>=3899n*S)throw Error("uniform native inverse chart bins");
console.log(JSON.stringify({scale:String(S),interval:[[String(mnum),String(mden)],[String(mnumHi),String(mdenHi)]],localUpper:String(alpha[1]),crossUpper:String(hh[1]),scalarRowUpper:rows.map(r=>r.map(String))}));

if(C8.some((row,i)=>row[i][0]<=0n))throw Error("original Green diagonal positivity");
const bins=[I8.slice(0,2),I8.slice(2,4),I8.slice(4)];
let traceUpper=0n,rds=zero();
for(const J of bins){
 let t=0n,umax=0n,vmax=0n;
 for(const r of J){if(C8[r][r][1]>0n)traceUpper+=4n*C8[r][r][1];
  let sumu=0n,sumv=0n;for(const c of J){const u=badAbs(C8[r][c]),v=badAbs(C8[c][r]);sumu+=u;sumv+=v;t+=u*u;}
  if(sumu>umax)umax=sumu;if(sumv>vmax)vmax=sumv;
 }
 const af=sc(sqrt(mul(iv(0n,umax),iv(0n,vmax))),2);
 rds=add(rds,div(iv(0n,4n*cd(t,S)),sub(one,af)));
}
rds=add(rds,div(sc(mul(hh,hh),12),sub(one,hh)));
const logDebt=rds[1]+traceUpper;
if(logDebt*1000n>=529n*S||rds[1]*1000n>=36n*S)throw Error("vacuum log bounds");
console.log(JSON.stringify({scale:String(S),logLower:String(-logDebt),logUpper:String(rds[1]),traceDebt:String(traceUpper)}));
function expHi(u){
 let s=one,v=one;for(let k=1;k<=10;k++){v=ldiv(mul(v,u),k);s=add(s,v);}
 return add(s,sc(ldiv(mul(v,u),11),2));
}
if(expHi(lo(529n,1000n))[1]*589n>=1000n*S||expHi(lo(36n,1000n))[1]*1000n>=1037n*S)throw Error("pointwise vacuum ratio bins");
console.log(JSON.stringify({pointwiseVacuum:["0.589","1.037"]}));
