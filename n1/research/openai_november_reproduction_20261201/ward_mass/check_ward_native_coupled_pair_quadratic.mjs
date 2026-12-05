// Standalone Node replay: heavy N36 two-pulse native signed Ward rows.
const N=36,S=10n**120n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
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
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), w=sub(lo(7n,2n),add(add(c1,c2),c3)), ww=add(add(add(mul(w,w),cn(1)),s12),st);
 const z=sqrt(sub(mul(ww,ww),sc(mul(w,w),4)));
 const r=div(sc(w,2),add(ww,z));
 const denominator=mul(z,add(cn(1),pow(r,36)));
 const H=(t)=> {let n=Math.floor(t/36);let k=t-n*36; return sc(div(sub(pow(r,k),pow(r,36-k)),denominator),n%2?-1:1)};
 const wt=w1*w2*w3;
 for(const t of tset){
  const y=H(t),up=H(t+1),dn=H(t-1);
  const a=sub(mul(w,y),ldiv(add(up,dn),2)),b=ldiv(sub(dn,up),2),f=mul(s12,y);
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
const ma=Array.from({length:(L+J+22)>>1},()=>Array.from({length:(L>>1)+8},zero));ma[0][0]=one;
for(let a=1;a<ma.length;a++)ma[a][0]=ldiv(sc(ma[a-1][0],2*a-1),2*(a+1));
for(let a=0;a<ma.length;a++)for(let k=1;k<ma[a].length;k++)ma[a][k]=ldiv(sc(ma[a][k-1],2*k+1),2*(a+k+1));
const T=Array.from({length:L+9},(_,i)=>Array.from({length:(L>>1)+8},(_,k)=>{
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
if(P[1]>=0n||D[0]<=0n||val[6][0]<=0n)throw Error("pair physical signs: "+ds(P)+";"+ds(D));
console.log({solves:dN*dN+tests.length,maxWitnessWidth:Number(maxwidth)/Number(S),Z:ds(mul(eb,zb)),out:val.map(ds),P:ds(P),D:ds(D)});

const tr=A=>A.map((_,i)=>A.map(r=>r[i])), signs=val.map(x=>x[0]>0n?1:x[1]<0n?-1:0);
const absQ=x=>iv(x[0]<=0n&&x[1]>=0n?0n:min(x.map(q=>q<0n?-q:q)),max(x.map(q=>q<0n?-q:q)));
const allCoeff=[];const both=[],caps=[lo(1n,3n),lo(1n,2n),lo(3n,4n),one];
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
 let residual=zero(),norm=zero();const local=caps.map(()=>zero());
 for(let i=0;i<dN;i++)for(let j=0;j<dN;j++){
   const w=mul(vmax[i],vmax[j]),f=sub(C[i][j],sc(constant,polyNorm(hom[i])*polyNorm(hom[j])));
   residual=add(residual,mul(w,absQ(f)));norm=add(norm,mul(w,absQ(C[i][j])));
   if(i+j)for(let c=0;c<caps.length;c++)local[c]=add(local[c],mul(absQ(C[i][j]),pow(caps[c],d0(idx[i])+d0(idx[j]))));
 }
 const glob=sub(sc(constant,s0),residual), lam=r===6?1n:10n**13n;
 const loc=local.map(u=>sub(sc(constant,s0),u));
 both.push({norm:ds(norm),glob:ds(glob),loc:loc.map(ds),constant:ds(constant),sign:s0});
 const lower=sc(absQ(val[r]),lam);
 aLower=add(aLower,lower);
 aUpper=add(aUpper,glob[0]>0n?lower:sc(norm,lam));
}
console.log({bounds:both,markLower:ds(aLower),markUpper:ds(aUpper)});
const IX=[];for(let d=0;d<=8;d++)for(let a=0;a<=d;a++)for(let b=0;b<=d-a;b++)IX.push([a,b,d-a-b]);
const mxid=new Map(IX.map((v,i)=>[v.join(),i]));
const Deg8=IX.map(d0);
const MEM=Array.from({length:17},(_,n)=>Array.from({length:17-n},(_,j)=>Array.from({length:17-n-j},(_,k)=>{
 if(n%2||j%2||k%2)return z;return lo(dfac1(n-1)*dfac1(j-1)*dfac1(k-1),dfac1(n+j+k+1));
})));
const mulp=(a,b)=>{const p=Array.from({length:a.length+b.length-1},zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]=add(p[i+j],mul(a[i],b[j]));return p;};
const LP=[[one],[z,one]];for(let d=1;d<8;d++){
 const p=mulp(LP[d],[z,cn(2*d+1)]);for(let j=0;j<LP[d-1].length;j++)p[j]=sub(p[j],sc(LP[d-1][j],d));
 LP.push(p.map(c=>ldiv(c,d+1)));
}
const Karr=Array.from({length:9},(_,p)=>IX.flatMap((v,j)=>{
 const d=Deg8[j],a=LP[p][d];if(!a||a[0]===0n&&a[1]===0n)return [];
 return [[v,sc(sc(a,fxs[d][v[0]]),fxs[d-v[0]][v[1]])]];
}));
const ang=(a,b,p)=>pp(Karr[p].flatMap(([v,t])=>{
 const u=a.map((x,j)=>x+v[j]),w=b.map((x,j)=>x+v[j]);
 if(u.some(i=>i%2)||w.some(i=>i%2))return [];
 return [mul(t,mul(MEM[u[0]][u[1]][u[2]],MEM[w[0]][w[1]][w[2]]))];
}));
const fact=[1n];for(let i=1;i<=L;i++)fact.push(fact.at(-1)*BigInt(i));
const leg=Array.from({length:L+1},(_,l)=>Array.from({length:9},(_,p)=>p>l||(l-p)%2?z:lo(BigInt(2*p+1)*fact[l],dfac1(l-p)*dfac1(l+p+1))));
const RAD=Array.from({length:9},(_,a)=>Array.from({length:9},(_,b)=>Array.from({length:9},(_,p)=>{
 if(a%2!==b%2||a%2!==p%2)return z;
 let o=z;
 for(let l=p;l<=L;l+=2){
  const v=leg[l][p];const s=(a+l)/2,t=(b+l)/2;
  for(let n=l;n<=L;n++){
   const r=n-l;
   o=add(o,sc(mul(mul(be[n],v),mul(T[r+8-a][s],T[r+8-b][t])),fxs[n][l]));
  }
 }
 return o;
})));
const IXX=IX.map((u,i)=>IX.map((v,j)=>{
 if(j<i)return null;
 if(u.some((a,k)=>(a-v[k])%2))return z;
 const a=Deg8[i],b=Deg8[j];let y=z;
 for(let p=a%2;p<=Math.min(a,b);p+=2)y=add(y,mul(ang(u,v,p),RAD[a][b][p]));
 return add(y,iv(-tb[1],tb[1]));
}));
for(let i=0;i<IX.length;i++)for(let j=0;j<i;j++)IXX[i][j]=IXX[j][i];
const convMap=idx.map(u=>idx.map(v=>mxid.get(u.map((x,j)=>x+v[j]).join())));
const EXPECT=[];
const M4=idx.map(u=>IX.map((v,j)=>{const w=v.map((a,k)=>a-u[k]);if(w.some(x=>x<0||x%2)||d0(w)>4)return zero();return cn(w.some(x=>x===4)?1:w.some(x=>x===2)?2:1);}));
const W2=IXX;
const oneM=IX.map(v=>v.some(x=>x%2)?z:cn(fact[4]/(fact[(8-d0(v))/2]*v.reduce((p,x)=>p*fact[x/2],1n))));
const inner=(A,B)=>A.reduce((p,v,i)=>add(p,con(v,B[i])),zero());
const den=inner(oneM.map(x=>oneM.map(y=>mul(x,y))),W2);
function overlap(a,b){if(a[0]>b[1]||a[1]<b[0])throw Error("independent extended moment mismatch "+ds(a)+" vs "+ds(b));}
overlap(den,zb);
let lower=zero(), upper=zero(), checked=0;
for(let r=0;r<7;r++){
 const C=allCoeff[r],C8=M4[0].map((_,i)=>M4[0].map((_,j)=>{
  let sh=zero();for(let u=0;u<idx.length;u++){if(M4[u][i][1]===0n)continue;
  for(let v=0;v<idx.length;v++)if(M4[v][j][1]!==0n)sh=add(sh,mul(C[u][v],mul(M4[u][i],M4[v][j])));}return sh;
 }));
 overlap(div(inner(C8,W2),den),div(inner(C,WO),zb));checked++;
 const CC=IX.map(()=>IX.map(zero));
 for(let a=0;a<idx.length;a++)for(let b=0;b<idx.length;b++)for(let c=0;c<idx.length;c++)for(let d=0;d<idx.length;d++){
  if(a*idx.length+b>c*idx.length+d)continue;
  const u=convMap[a][c],v=convMap[b][d],w=W2[u][v];
  if(w[0]===0n&&w[1]===0n)continue;
  const p=mul(C[a][b],C[c][d]),t=sc(p,a===c&&b===d?1:2);
  CC[u][v]=add(CC[u][v],t);
 }
 const p=div(inner(C,WO),zb);const q=div(inner(CC,W2),den);const v=sub(q,mul(p,p));
 if(v[0]<=0n)throw Error("native reference variance failed positive interval: "+ds(v));
 const ap=p[0]>0n?p:neg(p);
 const tight=sqrt(q);
 const lam=r===6?1n:10n**13n;
 lower=add(lower,sc(ap,lam));upper=add(upper,sc(tight,lam));
 EXPECT.push({mean:ds(p),sd:ds(sqrt(v)),cf:ds(div(sqrt(v),ap)),rootSecond:ds(tight)});
}
const signed=allCoeff.map(C=>div(inner(C,WO),zb));
const ZP=sc(sub(mul(signed[1],signed[2]),mul(signed[0],signed[3])),2),ZD=sc(add(mul(signed[4],signed[1]),mul(signed[5],signed[0])),-2);
const capA=iv(lower[0],upper[1]);const normp=div(ZP,mul(capA,capA)),normd=div(ZD,mul(capA,capA));
console.log({meanMomentChecks:checked,rows:EXPECT,mark:ds(capA),normp:ds(normp),normd:ds(normd)});

function squareMoment(C){
 const CC=IX.map(()=>IX.map(zero));
 for(let a=0;a<idx.length;a++)for(let b=0;b<idx.length;b++)for(let c=0;c<idx.length;c++)for(let d=0;d<idx.length;d++){
  if(a*idx.length+b>c*idx.length+d)continue;
  const u=convMap[a][c],v=convMap[b][d],w=W2[u][v];
  if(w[0]===0n&&w[1]===0n)continue;
  CC[u][v]=add(CC[u][v],sc(mul(C[a][b],C[c][d]),a===c&&b===d?1:2));
 }
 return div(inner(CC,W2),den);
}
const la=Array.from({length:7},(_,i)=>i===6?1n:10n**13n);
const ss=signed.map((x,i)=>cn((x[0]>0n?1n:-1n)*la[i]));
const lc=vec=>idx.map((_,i)=>idx.map((_,j)=>con(vec,allCoeff.map(C=>C[i][j]))));
const sC=lc(ss),mS=con(ss,signed),vS=sub(squareMoment(sC),mul(mS,mS));
const absInt=x=>iv(min(x.map(a=>a<0n?-a:a)),max(x.map(a=>a<0n?-a:a)));
const upperSqrt=x=>{if(x[1]<0n)throw Error("negative upper PSD");return iv(sqrt(iv(0n,x[1]))[1]);};
const dg=iv(capA[1]-mS[0]);
const readers=[
 [neg(signed[3]),signed[2],signed[1],neg(signed[0]),z,z,z],
 [neg(signed[5]),neg(signed[4]),z,z,neg(signed[1]),neg(signed[0]),z]
].map(v=>v.map(x=>sc(x,2)));
const qraw=[ZP,ZD];
const table=readers.map((g,k)=>{
 const c=div(con(g,signed),mS);
 const g0=g.map((p,i)=>sub(p,mul(ss[i],c)));
 const kcap=iv(max(g0.map((p,i)=>ldiv(absInt(p),la[i])[1])));
 const res=squareMoment(lc(g0));
 const markLeak=mul(absInt(c),upperSqrt(sc(dg,2)));
 const out=Array.from({length:90},(_,j)=>{
   const f=j+5,d=ldiv(sc(mS,f),100);
   const u=sub(mS,d),gap2=mul(u,u);
   const prob=div(iv(vS[1]),add(iv(vS[1]),gap2));
   const loss=add(div(iv(res[1]),d),mul(mul(kcap,kcap),mul(d,prob)));
   const sd=div(add(upperSqrt(loss),markLeak),sqrt(capA));
   return [f,sd,div(mul(capA,sd),absInt(qraw[k]))];
 });
 const sel=out.reduce((u,v)=>u[1][1]<v[1][1]?u:v);
 return {conditionSDS:ds(upperSqrt(res)),markLeak:ds(markLeak),K:ds(kcap),thresholdPercent:sel[0],firstOrderAbsoluteSd:ds(sel[1]),firstOrderRelativeSd:ds(sel[2])};
});
console.log({varSignedMark:ds(vS),signedMarkMean:ds(mS),deltaAUpper:ds(dg),table});

const rowBounds=Array.from({length:6},(_,j)=>{
 const c=div(signed[j],mS), g0=ss.map((p,i)=>sub(cn(i===j?1:0),mul(p,c)));
 const kcap=iv(max(g0.map((p,i)=>ldiv(absInt(p),la[i])[1])));
 const res=squareMoment(lc(g0));
 const markLeak=mul(absInt(c),upperSqrt(sc(dg,2)));
 const out=Array.from({length:180},(_,k)=>{
   const f=2*k+1,d=ldiv(sc(mS,f),400);
   const u=sub(mS,d),gap2=mul(u,u);
   const prob=div(iv(vS[1]),add(iv(vS[1]),gap2));
   const loss=add(div(iv(res[1]),d),mul(mul(kcap,kcap),mul(d,prob)));
   return [f,div(add(upperSqrt(loss),markLeak),sqrt(capA))];
 });
 const sel=out.reduce((u,v)=>u[1][1]<v[1][1]?u:v);
 return sel;
});
const sd=rowBounds.map(x=>x[1]);
const quadratic=[sc(add(mul(sd[1],sd[2]),mul(sd[0],sd[3])),2),sc(add(mul(sd[4],sd[1]),mul(sd[5],sd[0])),2)];
const rel=quadratic.map((s,i)=>div(mul(s,mul(capA,capA)),absInt(qraw[i])));
console.log({rowBounds:rowBounds.map(([f,x])=>({f,sd:ds(x)})),quadratic:quadratic.map(ds),relativeQuadratic:rel.map(ds)});

let uChecks=0;
const QP=(x,y)=>x[1]*y[2]+x[2]*y[1]-x[0]*y[3]-x[3]*y[0];
const QD=(x,y)=>-x[4]*y[1]-x[1]*y[4]-x[5]*y[0]-x[0]*y[5];
function checkU(xs,weights,n){
 const W=weights.reduce((a,b)=>a+b),C=BigInt(n*(n-1)/2), N=BigInt(n);
 const m=xs[0].map((_,j)=>xs.reduce((v,x,i)=>v+weights[i]*x[j],0n));
 const y=xs.map(x=>x.map((v,i)=>W*v-m[i])), h=[QP,QD], q=h.map(f=>f(m,m)), z=xs.map(x=>x.map(t=>W*t));
 const obs=[[0n,0n],[0n,0n]], obs0=[0n,0n];
 function enumerate(path,w){
   if (path.length<n) { z.forEach((x,i)=>enumerate([...path,x],w*weights[i])); return; }
   const val=h.map((f,k)=>{let sum=-C*q[k];for(let i=0;i<n;i++)for(let j=0;j<i;j++)sum+=f(path[i],path[j]);return sum});
   for(let i=0;i<2;i++){obs0[i]+=w*val[i];for(let j=0;j<2;j++)obs[i][j]+=w*val[i]*val[j];}
 }
 enumerate([],1n);
 for(let k=0;k<2;k++){
   if(obs0[k]!==0n)throw Error("biased U-statistic");uChecks++;
   for(let l=0;l<2;l++){
      let first=0n, deg=0n;
      for(let i=0;i<y.length;i++){
         first+=weights[i]*h[k](m,y[i])*h[l](m,y[i]);
         for(let j=0;j<y.length;j++)deg+=weights[i]*weights[j]*h[k](y[i],y[j])*h[l](y[i],y[j]);
      }
      const expected=(4n*C*C/N)*W**(N-1n)*first+C*W**(N-2n)*deg;
      if(obs[k][l]!==expected)throw Error("bad exact mixed U covariance");uChecks++;
   }
 }
}
for(let j=1;j<=40;j++) {
 const vals=Array.from({length:4},(_,i)=>Array.from({length:6},(_,k)=>BigInt(((1+j)*(1+i)*(3+k)*(7+i+k)+11*j*i+13*k*k)%(19+i)-8)));
 for(let n=2;n<=5;n++) checkU(vals,[BigInt(j),3n,2n,5n],n);
}
console.log({exactPooledUCovarianceChecks:uChecks});

 // Exact absolute-law normalized fixture (coordinates scaled by eight).
 const exPlus=[3n,1n,1n,3n,0n,0n], exMinus=[-3n,1n,1n,-3n,0n,0n], exMid=[0n,1n,1n,0n,0n,0n];
 if(QP(exPlus,exPlus)!==-16n||QP(exMinus,exMinus)!==-16n||QP(exMid,exMid)!==2n)throw Error("same-exterior obstruction");
 if(QP(exPlus,exMinus)!==20n)throw Error("wrong cross-exterior contraction");
 console.log({sameExteriorSignCounterexampleChecks:4});

const relNumer=[3977n,2140n],linearNumer=[51200n,36900n],totalNumer=[36500n,26200n],common=1000000n;
for(let i=0;i<2;i++){
 if(rel[i][1]*common>=relNumer[i]*S)throw Error("native outward relative quadratic bound");
 if(linearNumer[i]**2n+2n*relNumer[i]**2n>=2n*totalNumer[i]**2n)throw Error("rounded complete-pair relative bound");
}
console.log({exactFinalCertificateChecks:4,relativeQuadraticUpper:relNumer.map(v=>Number(v)/1e6),completePairRelativeUpper:totalNumer.map(v=>Number(v)/1e6)});
