// Actual Wilson coupled pair: exact structural checks using integer polynomials.
let checks=0;const ck=(v,msg)=>{if(!v)throw Error(msg);checks++};
const base=64, weight=Array.from({length:8},(_,i)=>base**i), ex=(m,i)=>Math.floor(m/weight[i])%base;
const C=(n)=>n===0n?new Map():new Map([[0,BigInt(n)]]), X=i=>new Map([[weight[i],1n]]);
function set(r,k,v){if(v===0n)r.delete(k);else r.set(k,v)}
function add(...p){const r=new Map();for(const a of p)for(const [k,v]of a)set(r,k,(r.get(k)??0n)+v);return r}
function sc(p,n){n=BigInt(n);const r=new Map();for(const[k,v]of p)set(r,k,n*v);return r}
function sub(a,b){return add(a,sc(b,-1))}
function mul(a,b){const r=new Map();for(const [i,x]of a)for(const [j,y]of b)set(r,i+j,(r.get(i+j)??0n)+x*y);return r}
const pow=(p,n)=>{let r=C(1n);for(let i=0;i<n;i++)r=mul(r,p);return r;};
const deriv=(p,i)=>{const r=new Map();for(const[m,v]of p){const j=ex(m,i);if(j)r.set(m-weight[i],v*BigInt(j))}return r};
const axes=k=>[4*k,4*k+1,4*k+2,4*k+3];
const N=(p,k)=>add(...axes(k).map(i=>mul(X(i),deriv(p,i))));
const gam=(p,q,k)=>sub(add(...axes(k).map(i=>mul(deriv(p,i),deriv(q,i)))),mul(N(p,k),N(q,k)));
const lap=(p,k)=>sub(add(...axes(k).map(i=>deriv(deriv(p,i),i))),add(N(N(p,k),k),sc(N(p,k),2)));
const Q=Array.from({length:8},(_,i)=>X(i)), [x0,x1,x2,x3,y0,y1,y2,y3]=Q;
const adj=add(sc(x0,5),sc(y0,5),...axes(0).map(i=>mul(Q[i],Q[i+4])));
const solved=sc(add(x0,y0,mul(x0,y0),...axes(0).slice(1).map(i=>sc(mul(Q[i],Q[i+4]),-1))),6);
const l=[mul(x0,x1),mul(x0,x2),mul(x0,x3),mul(y0,y1),mul(y0,y2),mul(y0,y3)];
const feats=[...l];for(let i=0;i<6;i++)for(let j=i;j<6;j++)feats.push(mul(l[i],l[j]));
ck(feats.length===27,'whole linear–quadratic basis');
const sourceRows=[
 mul(mul(x0,x1),add(C(23n),sc(mul(y1,y2),11))),
 mul(mul(y0,y2),sub(C(7n),sc(mul(x2,x3),5))),
 mul(mul(x1,x2),mul(y2,y3))
];
const H=add(...sourceRows.map(y=>mul(y,y)));
const b0=(h,p,k)=>add(mul(h,lap(p,k)),gam(h,p,k));
const b1=(h,p,E,k)=>mul(h,gam(E,p,k));
function evalPoly(p,b){let out=0n;for(const[k,v]of p){let mon=v;for(let i=0;i<8;i++)mon*=b[i]**BigInt(ex(k,i));out+=mon}return out}
function eq(a,b){return sub(a,b).size===0}
const den=[1n];for(let i=0;i<28;i++)den.push(den.at(-1)*BigInt(4+2*i));
const fac=n=>{let o=1n;for(let j=n;j>0;j-=2)o*=BigInt(j);return o};
function int1(p,k){
 const r=new Map(),axis=axes(k);
 for(const [m,v]of p){
  const e=axis.map(i=>ex(m,i));if(e.some(t=>t%2))continue;
  const j=e.reduce((a,x)=>a+x,0)/2;
  if(j>=den.length)throw Error('moment limit');
  const w=e.reduce((a,t)=>a*fac(t-1),v)*den.at(-1)/den[j];
  const rest=m-e.reduce((a,t,i)=>a+t*weight[axis[i]],0);
  set(r,rest,(r.get(rest)??0n)+w)
 }return r
}
const int2=p=>int1(int1(p,0),1).get(0)??0n;
const independentOutsideZero=[
[1n,0n,0n,0n,1n,0n,0n,0n],
[0n,0n,1n,0n,0n,1n,0n,0n],
[-1n,0n,0n,0n,0n,0n,0n,1n]
];
for(const E of [adj,solved]){
 const En=Array.from({length:5},(_,i)=>pow(E,i));
 for(let j=0;j<feats.length;j++)for(const k of [0,1]){
  const p=feats[j],u=b0(H,p,k),w=b1(H,p,E,k);
  for(const q of independentOutsideZero)ck(evalPoly(u,q)===0n&&evalPoly(w,q)===0n,'control vanishes at common source zeros');
  // Exact raw directional parameter derivative at fixed polynomial source (no model Gibbs).
  ck(eq(add(mul(E,u),w),b0(mul(E,H),p,k)),'transported Wilson derivative constant coefficient');
  ck(eq(mul(E,w),b1(mul(E,H),p,E,k)),'transported Wilson derivative linear coefficient');
  for(let n=0;n<5;n++){
   // n! times coefficient of beta^n in exp(beta E)[u+beta w].
   const poly=add(mul(En[n],u),n?sc(mul(En[n-1],w),n):C(0n));
   ck(int1(poly,k).size===0,'formal conditional exact weighted divergence');
   // Three phase witnesses per direction; another rational Gram verification.
   for(const i of [(5*j+2)%27,(j+9)%27,j]){
    const test=feats[i];
    ck(int2(add(mul(test,poly),mul(mul(En[n],H),gam(test,p,k))))===0n,'physical coupled Gram IBP');
   }
  }
 }
}
function dot(a,b){return a.reduce((s,v,i)=>s+v*b[i],0n)}
const A=(a,b)=>a.map((v,i)=>v+b[i]), S=(a,c)=>a.map(x=>c*x);
const m=(a,b)=>{const out=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]+=a[i]*b[j];return out};
const tr=a=>a.concat([0n,0n,0n]).slice(0,3);
for(let j=0;j<192;j++){
 const x=Array.from({length:3},(_,i)=>BigInt((j*(2*i+1)+i*i+2)%23-11)),
       y=Array.from({length:3},(_,i)=>BigInt((j*(2*i+3)-3*i+7)%29-14));
 const R=dot(x,x),U=dot(y,y),V=dot(x,y);
 // Scale exact scalar quaternions by 8 in their t=1/beta series.
 const x0=[8n,-4n*R,-R*R],y0=[8n,-4n*U,-U*U];
 const E64=tr(A(A(S(x0,40n),S(y0,40n)),A(tr(m(x0,y0)),[0n,64n*V,0n])));
 ck(E64[0]===64n*11n,'actual physical action null shift');
 const pE64=[-E64[1],-E64[2],0n];
 const p64=tr(A(A(S(tr(m(x0,x0)),3n*R),S(tr(m(y0,y0)),3n*U)),S(tr(m(x0,y0)),-V)));
 ck(pE64[0]===p64[0],'true beta response aligns with one quadratic mode');
 ck(pE64[1]-p64[1]===16n*(15n*(R*R+U*U)-R*U-2n*(R+U)*V),'true fourth-order energy residual');
}
console.log(JSON.stringify({checks,exact:'BigInt integer polynomial / rational Haar moment identities',phaseFeatures:27,weightedTaylorOrder:4,actualSaddleTypes:['adjacent','shared-solved'],limitations:'structural; exact physical AP coefficient data inherited independently'}));
