// Standalone native N36 real bare-mass four-link raw signed Ward intervals.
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

const one=cn(1),badAbs=a=>max(a.map(x=>x<0n?-x:x));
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

let old=0n,oldlo=0n;
for(const r of W)for(const w of r){old+=badAbs(w);oldlo+=w[0]>=0n?w[0]:w[1]<0n?-w[1]:0n;}
const oo=div(iv(oldlo,old),zb);
if(oo[0]<=118668n*S||oo[1]>=118669n*S||wnorm[1]*1000000n>=12426696n*S)throw Error("actual Wilson weight TV bins");
console.log(JSON.stringify({scale:String(S),newNodes:d60.length**2,oldNodes:dN*dN,sum:wsum.map(String),oldTV:oo.map(String),newTVUpper:String(wnorm[1])}));

