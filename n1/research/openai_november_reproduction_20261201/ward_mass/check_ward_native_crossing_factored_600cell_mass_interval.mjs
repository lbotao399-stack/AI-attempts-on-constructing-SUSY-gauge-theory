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
const prep=p=>{const r=sqnorm(p),w=sub(cn(1),r);return {p,r,s:sqrt(iv(w[0]<0n?0n:w[0],w[1]))};};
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
function logatanh(x){
 let t=x,acc=cn(0),sq=mul(x,x);
 for(let k=0;k<136;k++){acc=add(acc,ldiv(t,2*k+1));t=mul(t,sq);}
 return add(sc(acc,2),iv(0n,4n));
}
const beta=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),8);
if(beta[0]<14n*S||beta[1]>15n*S)throw Error("beta calibration");
const h=sc(beta,5),pp=a=>a.reduce(add,cn(0));
function et(a,n){let q=[one];for(let j=1;j<=n;j++)q.push(ldiv(mul(q.at(-1),a),j));return q;}
const L=100,J=330,he=et(h,J+1),be=et(beta,L+1),
 te=iv(0n,2n*he[J+1][1]),tb=iv(0n,2n*be[L+1][1]),td=iv(0n,2n*be[L][1]);
const eh=div(one,add(pp(he.slice(0,J+1)),te)),eb=div(one,add(pp(be.slice(0,L+1)),tb));
const ma=Array.from({length:(L+J+10)>>1},()=>Array.from({length:(L>>1)+4},zero));ma[0][0]=one;
for(let a=1;a<ma.length;a++)ma[a][0]=ldiv(sc(ma[a-1][0],2*a-1),2*(a+1));
for(let a=0;a<ma.length;a++)for(let k=1;k<ma[a].length;k++)ma[a][k]=ldiv(sc(ma[a][k-1],2*k+1),2*(a+k+1));
const T=Array.from({length:L+5},(_,i)=>Array.from({length:(L>>1)+3},(_,k)=>{
 let z=zero();for(let j=i%2;j<=J;j+=2)z=add(z,mul(he[j],ma[(i+j)>>1][k]));
 return mul(eh,add(z,te));
}));

const ds=v=>v.map(q=>Number(q)/Number(S));
const idx=[];for(let d=0;d<=4;d++)for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++)idx.push([i,j,d-i-j]);
const d0=a=>a.reduce((p,q)=>p+q,0);
const dN=idx.length;
const NODES=idx.map(k=>k.map(i=>lo(BigInt(i),16n)));
const fxs=Array.from({length:112},(_,n)=>Array.from({length:n+1},(_,k)=>{let o=1n;for(let j=1;j<=k;j++)o=o*BigInt(n-j+1)/BigInt(j);return o;}));
const dfac0=n=>{let o=1n;for(let k=n;k>0;k-=2)o*=BigInt(k);return o;};
const dfacs=Array.from({length:116},(_,i)=>dfac0(i));
const dfac1=d=>d<0?1n:dfacs[d];
function conv(u,v){
 return Array.from({length:L+1},(_,i)=>fxs[i].reduce((p,x,j)=>p+x*u[j]*v[i-j],0n));
}
function wangular(a0,b0){
 if(a0.some((x,j)=>(x-b0[j])%2))return null;
 let t=a0.map((a,j)=>Array.from({length:L+1},(_,k)=>(a+k)%2?0n:dfac1(a+k-1)*dfac1(b0[j]+k-1)));
 t=conv(conv(t[0],t[1]),t[2]);
 const ad=d0(a0),bd=d0(b0);
 return t.map((a,l)=>a===0n?zero():lo(a,dfac1(ad+l+1)*dfac1(bd+l+1)));
}
const WO=idx.map((a,i)=>idx.map((b,j)=>{
 if(j<i)return null;const al=d0(a),bl=d0(b),w=wangular(a,b);
 if(!w)return zero();let val=zero();
 for(let l=0;l<=L;l++){
  if(w[l][1]===0n)continue;
  let x=(l+al)/2,y=(l+bl)/2,wa=w[l];
  for(let n=l;n<=L;n++){
   const r=n-l,u=T[r+4-al][x],v=T[r+4-bl][y];
   val=add(val,sc(mul(mul(wa,be[n]),mul(u,v)),fxs[n][l]));
  }
 }
 return add(val,iv(-tb[1],tb[1]));
}));
for(let i=0;i<dN;i++)for(let j=0;j<i;j++)WO[i][j]=WO[j][i];
const wa0=wangular([0,0,0],[0,0,0]);let zw=zero();
for(let l=0;l<=L;l+=2)for(let n=l;n<=L;n++)zw=add(zw,sc(mul(mul(wa0[l],be[n]),mul(T[n-l][l/2],T[n-l][l/2])),fxs[n][l]));
const zb=add(zw,iv(-tb[1],tb[1]));
function p1(a,b){
 return Array.from({length:a.length+b.length-1},(_,k)=>a.reduce((s,v,j)=>add(s,k>=j&&k-j<b.length?mul(v,b[k-j]):zero()),zero()));
}
const nP=[[one]];
for(let j=0;j<4;j++)nP.push(p1(nP[j],[cn(-j),cn(16)]).map(x=>ldiv(x,j+1)));
const Dmat=idx.map((mon)=>idx.map((i)=>{
 return idx.reduce((acc,k)=>{
   if(k.some((r,j)=>r<i[j]||r<mon[j]))return acc;
   let v=bigSign(d0(k)-d0(i));for(let j=0;j<3;j++)v*=fxs[k[j]][i[j]];
   const p=mon.reduce((a,s,j)=>mul(a,nP[k[j]][s]),one);
   return add(acc,sc(p,v));
 },zero());
}));
function bigSign(d){return d%2?-1n:1n}
function con(x,y){return x.reduce((a,w,i)=>add(a,mul(w,y[i])),zero());}
const W0=Dmat.map((_,i)=>WO.map(row=>con(row,Dmat.map(d=>d[i]))));
const W=W0.map(row=>Dmat.map((_,i)=>con(row,Dmat.map(d=>d[i]))));
function isolatedMarks(){const one=cn(1),h=sc(beta,6),J=400;
const e=[one];for(let j=1;j<=J+1;j++)e.push(ldiv(mul(e.at(-1),h),j));
if(2n*h[1]>=BigInt(J+2)*S)throw Error("bad Taylor tail weight");
const t=iv(0n,2n*e[J+1][1]);
const b=[one];for(let j=1;j<=J/2+4;j++)b.push(ldiv(sc(b.at(-1),2*j-1),2*(j+1)));
const m=[0,1,2,3].map(k=>add(e.slice(0,J+1).reduce((a,v,j)=>j%2?a:add(a,mul(v,b[(j>>1)+k])),zero()),t));
const a=m.map(x=>div(x,m[0]));
const D=sub(a[2],mul(a[1],a[1]));
const sm=div(sub(a[3],mul(a[1],a[2])),D);
const pr=div(sub(mul(a[1],a[3]),mul(a[2],a[2])),D);
const delta=sqrt(sub(mul(sm,sm),sc(pr,4)));
const x=ldiv(sub(sm,delta),2),y=ldiv(add(sm,delta),2), w=div(sub(y,a[1]),sub(y,x)),v=sub(one,w);
if(x[0]<=0n||y[1]>=S||x[1]>=y[0]||w[0]<=0n||v[0]<=0n)throw Error("bad nodes or weights");
for(let k=0;k<4;k++){const t=add(mul(w,pow(x,k)),mul(v,pow(y,k)));if(t[0]>a[k][1]||t[1]<a[k][0])throw Error("nonexact moment");}
 return {rs:[x,y],ws:[w,v]}; }


function design(){
 const P=[0,1,2,3],rows=[],h=halfDesign(),ph=ldiv(add(one,sqrt(cn(5))),2),phM=sub(ph,one);
 const mk=(v,sign)=>v.map((x,i)=>sign[i]?sc(x,sign[i]):x);
 for(let i=0;i<4;i++)rows.push(P.map(j=>i===j?one:zero()));
 for(let j=0;j<8;j++)rows.push([h,...[0,1,2].map(i=>sc(h,j>>i&1?-1:1))]);
 const perms=x=>x.length===0?[[]]:x.flatMap((a,i)=>perms(x.filter((_,j)=>j!==i)).map(r=>[a,...r]));
 const ev=perms(P).filter(p=>p.reduce((a,v,i)=>a+p.slice(i+1).filter(w=>v>w).length,0)%2===0);
 const vals=[zero(),h,ldiv(ph,2),ldiv(phM,2)];
 for(const p of ev)for(let j=0;j<8;j++){
  const fs=p.map(i=>i===0?0:j>>(i-1)&1?-1:1);
  if(fs.find(s=>s)!==1)continue;
  rows.push(mk(p.map(i=>vals[i]),fs));
 }
 if(rows.length!==60)throw Error("600-cell antipodal count");
 return rows;
}
function halfDesign(){return lo(1n,2n);}
const df0=[1n,1n,2n,6n,24n];
const four=idx.map(t=>[4-d0(t),...t]);
function kh(x){
 const powers=x.map(z=>[one,z,pow(z,2),pow(z,3),pow(z,4)]);
 const mon=(r,d)=>sc(r.reduce((p,k,j)=>mul(p,powers[j][k]),one),df0[d]/r.reduce((v,k)=>v*df0[k],1n));
 return four.map(r=>{
   let q=sc(mon(r,4),80);
   for(let i=0;i<4;i++)if(r[i]>=2){
    const t=r.slice();t[i]-=2;
    q=sub(q,sc(mon(t,2),48));
    for(let j=0;j<4;j++)if(t[j]===2)q=add(q,cn(3));
   }
   return q;
 });
}
const d60=design(),CS=d60.map(kh),CW=CS.map(q=>WO[0].map((_,i)=>con(q,WO.map(r=>r[i]))));
const BW=CW.map(q=>CS.map(r=>ldiv(div(con(q,r),zb),3600)));
let wsum=zero(),wnorm=zero();
for(const r of BW)for(const w of r){wsum=add(wsum,w);wnorm=add(wnorm,iv(0n,badAbs(w)));}
if(wsum[0]>S||wsum[1]<S||wnorm[1]>35n*S)throw Error("Reproducing signed weights");

function integrateCase(args){
const val=Array.from({length:7},zero);
if(args.length!==3||args.some((x,i)=>!(i<2?[0,1]:[-1,0,1]).includes(x)))throw Error("usage: node file.mjs lowerNum lowerDen upperNum upperDen i j t");
const [ii,jj,dir]=args,{rs,ws}=isolatedMarks();const q0=sqrt(rs[ii]),src=sqrt(sub(one,rs[ii]));
b=sqrt(rs[jj]);a=sqrt(sub(one,rs[jj]));fv=[a,z,z];
const t=dir?sc(sqrt(lo(3n,5n)),dir):zero(),u0=[mul(src,t),mul(src,sqrt(sub(one,mul(t,t)))),z];
for(let i=0;i<60;i++)for(let j=0;j<60;j++){
 const p=read(q0,u0,d60[i].slice(1),d60[j].slice(1)),w=BW[i][j];
 for(let k=0;k<7;k++)val[k]=add(val[k],mul(w,p[k]));
}
const aw=dir?lo(5n,18n):lo(4n,9n),wt=mul(aw,mul(ws[ii],ws[jj]));
if(wt[0]<=0n||val[6][0]<=0n)throw Error("nonpositive quadrature weight or selected case vacuum");
console.log(JSON.stringify({rule:"600-cell projected-W",totalVariationUpper:String(wnorm[1]),pivotMin:String(pivotMin),Hsup:String(Hsup),interval:[[String(mnum),String(mden)],[String(mnumHi),String(mdenHi)]],case:args,S:String(S),weight:wt.map(String),raw:val.map(v=>v.map(String)),weighted:val.map(v=>mul(v,wt).map(String)),cofactorSolves:3600}));
}
const mode=process.argv.slice(6).map(Number);if(mode.length%3||!mode.length)throw Error("pass consecutive triples i j d");for(let j=0;j<mode.length;j+=3)integrateCase(mode.slice(j,j+3));

