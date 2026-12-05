// Full native mass derivative jet over closed heavy interval ±10^-5. Same cofactor sources, true protected score and residual.
// Standalone Node replay: heavy N36 two-pulse native signed Ward rows.
const N=36,S=10n**120n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);

const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),iadd=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),ineg=a=>iv(-a[1],-a[0]),isub=(a,b)=>iadd(a,ineg(b));
const imul=(a,b)=>{const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],t=a[1]*b[1],m0=p<q?p:q,m1=r<t?r:t,M0=p>q?p:q,M1=r>t?r:t;return iv(fd(m0<m1?m0:m1,S),cd(M0>M1?M0:M1,S));};
const isc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0]);};
const ild=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const idiv=(a,b)=>{if(b[0]<=0n)throw Error("nonpositive interval mass-jet denominator");let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
const zz=iv(0n),setd=(x,d)=>{if(d)x.d=d;return x};
const add=(a,b)=>setd(iadd(a,b),(!a.d&&!b.d)?null:iadd(a.d||zz,b.d||zz)),neg=a=>setd(ineg(a),a.d?ineg(a.d):null),sub=(a,b)=>setd(isub(a,b),(!a.d&&!b.d)?null:isub(a.d||zz,b.d||zz));
const mul=(a,b)=>setd(imul(a,b),(!a.d&&!b.d)?null:a.d&&b.d?iadd(imul(a.d,b),imul(a,b.d)):a.d?imul(a.d,b):imul(a,b.d));
const sc=(a,k)=>setd(isc(a,k),a.d?isc(a.d,k):null),ldiv=(a,k)=>setd(ild(a,k),a.d?ild(a.d,k):null);
const div=(a,b)=>{const v=idiv(a,b);return setd(v,(!a.d&&!b.d)?null:idiv(isub(a.d||zz,b.d?imul(v,b.d):zz),b));};
function atan(q){let a=cn(0);for(let j=0;j<96;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);const v=iv(l,h+1n); return setd(v,a.d?idiv(a.d,isc(v,2)):null)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);
const tset=Array.from({length:27},(_,j)=>j-13),xset=[-1,0,1];
let kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:4},zero)])));
let neutral=Object.fromEntries([11,12,13].map(t=>[t,Array.from({length:5},zero)]));
const nodes=Array.from({length:19},(_,n)=>[Cs(2*n),Sn(2*n),n===0||n===18?1:2]);
for(const [c1,s1,w1] of nodes)for(const [c2,s2,w2] of nodes)for(const [c3,s3,w3] of nodes){
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), w=sub(add(lo(7n,2n),setd(iv(-lo(1n,10n**5n)[1],lo(1n,10n**5n)[1]),cn(1))),add(add(c1,c2),c3)), ww=add(add(add(mul(w,w),cn(1)),s12),st);
 const vs=add(s12,st), dminus=sub(w,cn(1)),dplus=add(w,cn(1));
 const z=sqrt(mul(add(mul(dminus,dminus),vs),add(mul(dplus,dplus),vs)));
 const r=div(sc(w,2),add(ww,z));
 const denominator=mul(z,add(cn(1),pow(r,36)));
 const H=(t)=> {let n=Math.floor(t/36);let k=t-n*36; return sc(div(sub(pow(r,k),pow(r,36-k)),denominator),n%2?-1:1)};
 const wt=w1*w2*w3;
 for(const t of tset){
  const y=H(t),up=H(t+1),dn=H(t-1);
  const a=add(mul(div(sub(sub(mul(w,w),cn(1)),vs),sc(w,2)),y),t===0?div(cn(1),sc(w,2)):zero()),b=t===0?zero():sc(div(add(pow(r,Math.abs(t)),pow(r,36-Math.abs(t))),mul(sc(w,2),add(cn(1),pow(r,36)))),t>0?1:-1),f=mul(s12,y);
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
const dim=48;
const I=i=>[Math.floor(i/6),Math.floor(i/3)%2,i%3];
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

const one=cn(1), z=zero(), b=lo(399n,401n), a=lo(40n,401n);
const fv=[a,z,z],sv=[z,a,z], plus=x=>x.reduce(add,zero());
function read(x,u,spec5,spec6){
 const axes=[prep(u),prep(fv),prep(spec5),prep(spec6)], color=sum(3,k=>mul(u[k],fv[k]));
 const M=Array.from({length:dim},(_,i)=>{const [av,h,c]=I(i);return Array.from({length:dim},(_,j)=>{const [bv,w,d]=I(j);return add(cn(i===j?1:0),tv(axes,0,site[av],h,c,bv,w,d));});});
 const rhs=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(j=>Array.from({length:dim},(_,i)=>{
    const [av,w,c]=I(i),v=R?j:1-j;
    return mul(u[c],sum(2,y=>R?sc(transverse(site[av],[r,y]),w===1-v?-2:0):sc(inv(site[av],[r,y])[w][v],j?-1:1)));
 })));
 let det=one;
 for(let i=0;i<dim;i++){
   if(M[i][i][0]<S/10n)throw Error('unsafe pivot');
   det=mul(det,M[i][i]);
   const irec=div(one,M[i][i]);
   for(let j=i+1;j<dim;j++){
      const f=mul(neg(M[j][i]),irec);if(f[0]===0n&&f[1]===0n)continue;
      for(let k=i+1;k<dim;k++)M[j][k]=add(M[j][k],mul(f,M[i][k]));
      for(let r=0;r<rhs.length;r++)rhs[r][j]=add(rhs[r][j],mul(f,rhs[r][i]));
   }
 }
 for(let k=dim-1;k>=0;k--){let irec=div(one,M[k][k]);for(let r=0;r<rhs.length;r++)rhs[r][k]=mul(sub(rhs[r][k],sum(dim-k-1,j=>mul(rhs[r][j+k+1],M[k][j+k+1]))),irec);}
 const fac=ldiv(mul(x,b),8*36*(36**3)), vf=mul(det,fac);
 const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
 cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(u=>{
   let sig=u===0?1:-1,nu=neutral[lag];
   const free=mul(color,ldiv(L===R?sc(nu[L?(u===0?1:2):(u===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   const v=L?u:1-u;
   const corr=sc(sum(2,x=>sum(dim,j=>{const [b,w,d]=I(j);return mul(sum(3,k=>mul(fv[k],tv(axes,L,[s,x],v,k,b,w,d))),rhs[2*i+u][j]);})),L?1:sig);
   rows[lag][u][2*L+R]=add(rows[lag][u][2*L+R],sc(mul(sub(free,corr),vf),sgn));
 }));
 const ef=(t,u)=>add(...rows[t][u].slice(0,2)), bf=(t,u)=>add(...rows[t][u].slice(2));
 return [...[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2)),...[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2)),...rows[12].map(plus),det];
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
const L=92,J=330,he=et(h,J+1),be=et(beta,L+1),
 te=iv(0n,2n*he[J+1][1]),tb=iv(0n,2n*be[L+1][1]),td=iv(0n,2n*be[L][1]);
const eh=div(one,add(pp(he.slice(0,J+1)),te)),eb=div(one,add(pp(be.slice(0,L+1)),tb));
const ma=Array.from({length:(L+J+110)>>1},()=>Array.from({length:(L>>1)+8},zero));ma[0][0]=one;
for(let a=1;a<ma.length;a++)ma[a][0]=ldiv(sc(ma[a-1][0],2*a-1),2*(a+1));
for(let a=0;a<ma.length;a++)for(let k=1;k<ma[a].length;k++)ma[a][k]=ldiv(sc(ma[a][k-1],2*k+1),2*(a+k+1));
const T=Array.from({length:L+50},(_,i)=>Array.from({length:(L>>1)+8},(_,k)=>{
 let z=zero();for(let j=i%2;j<=J;j+=2)z=add(z,mul(he[j],ma[(i+j)>>1][k]));
 return mul(eh,add(z,te));
}));

const ds=v=>v.map(q=>Number(q)/Number(S));
const idx=[];for(let d=0;d<=4;d++)for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++)idx.push([i,j,d-i-j]);
const d0=a=>a.reduce((p,q)=>p+q,0);
const dN=idx.length;
const NODES=idx.map(k=>k.map(i=>lo(BigInt(i),4n)));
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
for(let j=0;j<4;j++)nP.push(p1(nP[j],[cn(-j),cn(4)]).map(x=>ldiv(x,j+1)));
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
const val=Array.from({length:7},zero);
const dat=[];const q0=lo(399n,401n),u0=[a,z,z];
function y2q(y){
 const h=add(one,sqnorm(y)),s=div(one,sqrt(h));
 return [y.map(v=>mul(v,s)),mul(h,h)];
}
const pts=NODES.map(y2q);
let mx=zero(),crossSecond=zero();
for(let i=0;i<dN;i++){
 const row=[];
 for(let j=0;j<dN;j++){
  const [x,A]=pts[i],[y,B]=pts[j],p=read(q0,u0,x,y),scal=mul(A,B),w=div(mul(W[i][j],scal),zb);
  for(let r=0;r<7;r++)val[r]=add(val[r],mul(w,p[r]));
  row.push(p.map(t=>mul(t,scal)));
 }
 dat.push(row);
}
function basis(y){
 let v=idx.map(mon=>mon.reduce((a,k,j)=>mul(a,pow(y[j],k)),one));
 return idx.map((_,i)=>con(v,Dmat.map(d=>d[i])));
}
const tests=[
 [[-1,3,2],[2,-1,1]],[[2,1,4],[-1,2,3]],[[3,-1,2],[-1,1,4]]
];
let maxwidth=0n;
for(const pair of tests){
 const ys=pair.map(k=>k.map(i=>lo(BigInt(i),23n))),[wx,wy]=ys.map(basis),[[x,A],[y,B]]=ys.map(y2q);
 const p=read(q0,u0,x,y);
 for(let r=0;r<7;r++){
  const pred=div(con(wx,dat.map(row=>con(wy,row.map(rr=>rr[r])))),mul(A,B));
  if(pred[0]>p[r][1]||pred[1]<p[r][0])throw Error("degree-four spectator reconstruction failed "+ds(pred)+" "+ds(p[r]));
  if(pred[1]-pred[0]>maxwidth)maxwidth=pred[1]-pred[0];
 }
}
const P=sc(sub(mul(val[1],val[2]),mul(val[0],val[3])),2);
const D=sc(add(mul(val[4],val[1]),mul(val[5],val[0])),-2);
if(val[6][0]<=0n)throw Error("pair physical signs: "+ds(P)+";"+ds(D));
console.log({solves:dN*dN+tests.length,maxWitnessWidth:Number(maxwidth)/Number(S),Z:ds(mul(eb,zb)),out:val.map(ds),P:ds(P),D:ds(D)});

const tr=A=>A.map((_,i)=>A.map(r=>r[i])), signs=val.map(x=>x[0]>0n?1:x[1]<0n?-1:0);
const absQ=x=>iv(x[0]<=0n&&x[1]>=0n?0n:min(x.map(q=>q<0n?-q:q)),max(x.map(q=>q<0n?-q:q)));
const allCoeff=[],maxnorm=[],normD=[];const both=[],caps=[lo(1n,3n),lo(1n,2n),lo(3n,4n),one];
const hom=idx.map(v=>[4-d0(v),...v]);
const vmax=hom.map(v=>sqrt(v.reduce((a,k)=>k?mul(a,pow(lo(BigInt(k),4n),k)):a,one)));
const polyNorm=v=>v.some(t=>t%2)?0n:BigInt(v.some(t=>t===4)?1:2);
let aLower=zero(),aUpper=zero();
for(let r=0;r<7;r++){
 const C0=tr(dat.map(u=>Dmat.map(c=>con(c,u.map(v=>v[r])))));
 const C=C0.map(row=>Dmat.map(d=>con(d,row))); allCoeff.push(C);
 if(C.some((row,i)=>row.length!==dN))throw Error("bad coefficient dimension");
 const angleMean=pp(C.map((row,i)=>con(row,WO[i])));
 const re=div(angleMean,zb);
 if(re[0]>val[r][1]||re[1]<val[r][0])throw Error("coefficient mean does not overlap physical nodal mean");
 const constant=C[0][0],s0=signs[r];
 let residual=zero(),norm=zero(),normd=zero();const local=caps.map(()=>zero());
 for(let i=0;i<dN;i++)for(let j=0;j<dN;j++){
   const w=mul(vmax[i],vmax[j]),f=sub(C[i][j],sc(constant,polyNorm(hom[i])*polyNorm(hom[j])));
   residual=add(residual,mul(w,absQ(f)));norm=add(norm,mul(w,absQ(C[i][j])));normd=add(normd,mul(w,absQ(C[i][j].d||zz)));
   if(i+j)for(let c=0;c<caps.length;c++)local[c]=add(local[c],mul(absQ(C[i][j]),pow(caps[c],d0(idx[i])+d0(idx[j]))));
 }
 const glob=sub(sc(constant,s0),residual), lam=r===6?1n:10n**13n;
 const loc=local.map(u=>sub(sc(constant,s0),u));
 maxnorm.push(norm);normD.push(normd); both.push({norm:ds(norm),glob:ds(glob),loc:loc.map(ds),constant:ds(constant),sign:s0});
 const lower=sc(absQ(val[r]),lam);
 aLower=add(aLower,lower);
 aUpper=add(aUpper,glob[0]>0n?lower:sc(norm,lam));
}
console.log({bounds:both,markLower:ds(aLower),markUpper:ds(aUpper)});

const sb=sc(beta,6),jet=et(sb,J+1),jt=2n*jet[J+1][1];
const jm=Array.from({length:4},(_,k)=>add(pp(jet.slice(0,J+1).map((v,j)=>(j+k)%2?zero():mul(v,ma[(j+k)/2][0]))),iv(-jt,jt)));
const Mu=jm.map(v=>div(v,jm[0]));
const Ap=sub(Mu[2],mul(Mu[1],Mu[1]));
const App=add(sub(Mu[3],sc(mul(Mu[1],Mu[2]),3)),sc(pow(Mu[1],3),2));
const b1=add(cn(5),ldiv(sc(add(Mu[1],mul(sb,Ap)),5),6));
const b2=add(ldiv(sc(add(Mu[1],mul(sb,Ap)),-25),216),ldiv(sc(add(sc(mul(beta,Ap),2),sc(mul(pow(beta,2),App),6)),25),36));
const aa=ldiv(b1,2),bb=ldiv(sub(b2,b1),8);

const dQ=38,Ks=220;
const lambda=ldiv(mul(beta,beta),4), t0=sc(lambda,26),t1=sc(lambda,10);
let tk=one;
let hs=Array.from({length:dQ+2},zero);
for(let k=0;k<=Ks;k++){
 for(let j=0;j<=Math.min(k,dQ+1);j++){
  let b=1n;for(let s=1;s<=j;s++)b=b*BigInt(k-s+1)/BigInt(s);
  hs[j]=add(hs[j],sc(mul(tk,pow(lo(5n,13n),j)),b));
 }
 tk=ldiv(mul(tk,t0),(k+1)*(k+2));
}
let tf=mul(tk,pow(lo(18n,13n),Ks+1));
for(let j=0;j<hs.length;j++)hs[j]=add(hs[j],iv(0n,2n*tf[1]));
const coeff=[];
for(let j=0;j<=dQ;j++){
 let rhs=sc(hs[j+1],26*(j+1));
 if(j>0)rhs=add(rhs,sc(hs[j],10*j));
 rhs=div(rhs,sc(beta,5));
 for(let k=1;k<=j;k++)rhs=sub(rhs,mul(coeff[j-k],hs[k]));
 coeff.push(div(rhs,hs[0]));
}
// |r I_2(βr)/I_1(βr)| <= (β/4)(26+25) on |y0|=5/2. Cauchy tail uniform on [-1,1].
const tep=div(mul(ldiv(sc(beta,51),4),pow(lo(2n,5n),dQ+1)),lo(3n,5n));
coeff[1]=add(coeff[1],cn(5));

coeff[0]=sub(coeff[0],pp(coeff));
function matrix(poly){
 const TM=Array.from({length:L+5},(_,i)=>Array.from({length:T[0].length},(_,k)=>pp(poly.map((c,j)=>mul(c,T[i+j][k])))));
 const symBound=pp(poly.map(c=>iv(max(c.map(x=>x<0n?-x:x)))))[1]/S+2n;
 return idx.map((a,i)=>idx.map((b,j)=>{
  const al=d0(a),bl=d0(b),w=wangular(a,b);
  if(!w)return zero();let val=zero();
  for(let l=0;l<=L;l++){
   if(w[l][1]===0n)continue;
   let x=(l+al)/2,y=(l+bl)/2,wa=w[l];
   for(let n=l;n<=L;n++){
    const r=n-l;
    val=add(val,sc(mul(mul(wa,be[n]),mul(T[r+4-al][x],TM[r+4-bl][y])),fxs[n][l]));
   }
  }
  return add(val,iv(-symBound*tb[1],symBound*tb[1]));
 }));
}
function marker(poly,err){
 const WM=matrix(poly),W0= Dmat.map((_,i)=>WM.map(row=>con(row,Dmat.map(d=>d[i]))));
 // W0[i][j] has y-node i, x coefficient j. Final W has x-node i, y-node j.
 const nweight=Dmat.map((_,i)=>W0.map(col=>div(con(col,Dmat.map(d=>d[i])),zb)));
 const M=Array.from({length:7},(_,k)=>{
  const reg=pp(dat.map((row,i)=>con(nweight[i],row.map(z=>z[k]))));
  const eps=mul(maxnorm[k],err)[1],de=mul(normD[k],err)[1];return add(reg,setd(iv(-eps,eps),iv(-de,de)));
 });
 return M.slice(0,6).map((u,j)=>sub(u,mul(val[j],div(M[6],val[6]))));
}
const q1=[neg(aa),zero(),aa],q2=[add(neg(aa),bb),zero(),sub(aa,sc(bb,2)),zero(),bb];
const minPoly=(p,q)=>p.map((a,j)=>sub(a,q[j]||zero()));
const truth=marker(coeff,sc(tep,2)), n1=marker(q1,zero()),n2=marker(q2,zero()),e1=marker(minPoly(coeff,q1),sc(tep,2)),e2=marker(minPoly(coeff,q2),sc(tep,2));
const Ward=(v)=>[sc(sub(add(mul(val[2],v[1]),mul(val[1],v[2])),add(mul(val[3],v[0]),mul(val[0],v[3]))),2),
 zero()].map((_,i)=>i===0? div(sc(sub(add(mul(val[2],v[1]),mul(val[1],v[2])),add(mul(val[3],v[0]),mul(val[0],v[3]))),2),mul(val[6],val[6])):div(sc(add(add(mul(val[1],v[4]),mul(val[4],v[1])),add(mul(val[0],v[5]),mul(val[5],v[0]))),-2),mul(val[6],val[6])));

const dobj=(v)=>v.map(x=>ds(x.d||zz));
const radius=lo(1n,10n**5n), window=iv(-radius[1],radius[1]);
function weightedGap(F,base){return F.map((q,j)=>iadd(base[j],imul(window,q.d||zz)));}
const centert=[[-1891339,-1891292],[-464730,-464713],[2490625,2490691],[1015119,1015165],[-1176745,-1176724],[-494405,-494385]].map(([x,y])=>iv(lo(BigInt(x),10n**24n)[0],lo(BigInt(y),10n**24n)[1]));
const sigs=[-1,-1,1,1,-1,-1];
function dec(x,y,d){return iv(lo(BigInt(x),10n**BigInt(d))[0],lo(BigInt(y),10n**BigInt(d))[1]);}
const centerWard=[dec(15412,15417,36),dec(-12255,-12253,36)];
const mr=weightedGap(truth,centert),MP=weightedGap(Ward(truth),centerWard);
const maxJ=F=>F.map(x=>max(x.map(q=>q<0n?-q:q)));
const allSigned=mr.every((v,j)=>sigs[j]>0?v[0]>0n:v[1]<0n)&&MP[0][0]>0n&&MP[1][1]<0n;
function radiusFor(coeff,margin){let b=1n;
 for(let j=12;j>=1;j--){const n=10n**BigInt(j);if(margin.every((v,k)=>maxJ([coeff[k].d||zz])[0]/n < (v[0]>0n?v[0]:-v[1])))b=n; else break;}
 return b.toString();
}
console.log({massRadius:1e-5,derTrue:dobj(truth),derProxy:dobj(n2),derResidual:dobj(e2),derWard:dobj(Ward(truth)),derWardProxy:dobj(Ward(n2)),derWardResidual:dobj(Ward(e2)),rowGap:mr.map(ds),wardGap:MP.map(ds),allSigned,realMass:ds(val[6])});
