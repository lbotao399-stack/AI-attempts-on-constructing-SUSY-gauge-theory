// Standalone Node replay: heavy N36 two-pulse native signed Ward rows.
const N=36,S=10n**72n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<65;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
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
const dim=36;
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
const z0=zero(),nonz=x=>x[0]!==0n||x[1]!==0n;
const mp=(x,y)=>nonz(x)&&nonz(y)?mul(x,y):z0;
const ad=(x,y)=>nonz(x)?nonz(y)?add(x,y):x:y;
const jc=a=>[a,z0,z0,z0], jn=a=>jc(cn(a));
const ja=(a,b)=>a.map((e,i)=>ad(e,b[i])), jx=(a,b)=>a.map((e,i)=>ad(e,neg(b[i])));
const jneg=a=>a.map(neg), js=(a,k)=>a.map(v=>nonz(v)?sc(v,k):z0), jd=(a,k)=>a.map(v=>nonz(v)?ldiv(v,k):z0);
const jm=(a,b)=>[mp(a[0],b[0]),ad(mp(a[0],b[1]),mp(a[1],b[0])),ad(mp(a[0],b[2]),mp(a[2],b[0])),ad(ad(mp(a[0],b[3]),mp(a[1],b[2])),ad(mp(a[2],b[1]),mp(a[3],b[0])))];
const jdiv=(a,b)=>{
 const v0=nonz(a[0])?div(a[0],b[0]):z0;
 const n1=ad(a[1],neg(mp(b[1],v0))),v1=nonz(n1)?div(n1,b[0]):z0;
 const n2=ad(a[2],neg(mp(b[2],v0))),v2=nonz(n2)?div(n2,b[0]):z0;
 const n3=ad(ad(a[3],neg(mp(b[1],v2))),ad(neg(mp(b[2],v1)),neg(mp(b[3],v0))));
 return [v0,v1,v2,nonz(n3)?div(n3,b[0]):z0];
};
const jzero=()=>jc(z0), jSum=(n,f)=>{let a=jzero();for(let i=0;i<n;i++)a=ja(a,f(i));return a};
const jtv=(axes,axis,mag,i,u,c,j,w,d)=>{
 const b=j^1;
 const row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 const fixed=neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2));
 return jc(mul(fixed,rot(axes[j>>1],c,d,j%2?1:-1)));
};
function solveJet(vectors,axis,seaOnly=false){const axes=vectors.map(prep);const color=vectors[0].map((x,i)=>mul(x,vectors[1][i])).reduce(add);
  const mat=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>{
    const [a,u,c]=I(i),[b,w,d]=I(j);
    return ja(jn(i===j?1:0),jtv(axes,axis,0,site[a],u,c,b,w,d));
  }));
  const rhs=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(u=>Array.from({length:dim},(_,i)=>{
    const [a,w,c]=I(i),v=R?u:1-u;
    return jc(mul(vectors[0][c],sum(2,y=>R?sc(transverse(site[a],[r,y]),w===1-v?-2:0):sc(inv(site[a],[r,y])[w][v],u?-1:1))));
  })));
  let det=jn(1);
  for(let i=0;i<dim;i++){
    const pivot=mat[i][i];if(pivot[0][0]<S/10n)throw Error('unsafe pivot '+pivot);
    det=jm(det,pivot);
    for(let j=i+1;j<dim;j++){
      const f=jdiv(jneg(mat[j][i]),pivot);
      for(let k=i+1;k<dim;k++)mat[j][k]=ja(mat[j][k],jm(f,mat[i][k]));
      for(let r=0;r<rhs.length;r++)rhs[r][j]=ja(rhs[r][j],jm(f,rhs[r][i]));
    }
  }
  if(seaOnly)return det;
  for(let k=dim-1;k>=0;k--)for(let r=0;r<rhs.length;r++)rhs[r][k]=jdiv(jx(rhs[r][k],jSum(dim-k-1,j=>jm(rhs[r][j+k+1],mat[k][j+k+1]))),mat[k][k]);
  const fac=ldiv(cn(1),8*36*(36**3));
  const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(jzero))]));
  cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(u=>{
   let free=zero(),sig=u===0?1:-1, nu=neutral[lag];
   {
    free=mul(color,ldiv(L===R?sc(nu[L?(u===0?1:2):(u===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   }
   const v=L?u:1-u;
   const corr=js(jSum(2,x=>jSum(dim,j=>{const [b,w,d]=I(j);return jm(jSum(3,k=>jm(jc(vectors[1][k]),jtv(axes,axis,L,[s,x],v,k,b,w,d))),rhs[2*i+u][j]);})),L?1:sig);
   rows[lag][u][2*L+R]=ja(rows[lag][u][2*L+R],js(jm(jm(jx(jc(free),corr),jc(fac)),det),sgn));
  }));

  const fs=(t,u)=>rows[t][u].reduce(ja);
  const ef=(t,u)=>ja(...rows[t][u].slice(0,2));
  const bf=(t,u)=>ja(...rows[t][u].slice(2));
  const tc=[0,1].map(u=>jd(jx(ef(13,u),ef(11,u)),2));
  const sr=[0,1].map(u=>jd(jx(jx(bf(13,u),ef(13,u)),jx(bf(11,u),ef(11,u))),2));
  return [...tc,...sr,fs(12,0),fs(12,1)];
}


const one=cn(1), z=zero(), b=lo(399n,401n), a=lo(40n,401n), fy=lo(1n,32n);
const fv=[a,z,z], vol=mul(b,b), px=sqrt(sub(mul(a,a),mul(fy,fy)));
const plus=x=>x.reduce(add,zero());
function read(sign,perp,twist){
 const x=[sc(fy,sign),perp===1?px:z,perp===2?px:z];
 const out=solveJet([x,fv,twist],0).map(e=>mul(e[0],vol));
 const sea=solveJet([x,fv,twist],0,true)[0];return [...out,sea];
}
function avg(perp,twist){const p=read(1,perp,twist),n=read(-1,perp,twist);return p.map((v,j)=>ldiv(add(v,n[j]),2));}
const dis=x=>x.map(v=>Number(v)/Number(S));

function certify(v,l,r,den){if(v[0]*den<=l*S||v[1]*den>=r*S)throw Error("directed enclosure "+v);}
const zp=avg(1,[z,a,z]), zm=avg(1,[z,neg(a),z]), axial=avg(1,[a,z,z]), perp=avg(2,[z,a,z]), base=avg(1,[z,z,z]);
certify(base[0],924638n,924640n,10n**32n);
certify(axial[0],3738121n,3738123n,10n**28n);
certify(zp[0],465951n,465953n,10n**28n);
certify(zm[0],-465768n,-465765n,10n**28n);
certify(perp[0],924777n,924781n,10n**32n);
const d=sub(zp[0],zm[0]);
if(d[0]*10n**25n<=931n*S)throw Error("two-point projected variation");
const C=(n,j)=>j<0||j>n?0n:j===0?1n:BigInt(n)*C(n-1,j-1)/BigInt(j);
const den=1n<<40n;let K=0n;
for(let i=0;i<=20;i+=2)for(let j=0;j<=20-i;j+=2)for(let k=0;k<=20-i-j;k+=2){
 const val=[i,j,k].reduce((m,v)=>m*BigInt(2*v+1)*C(v,v/2)**2n,1n);
 K+=val*(den>>(2n*BigInt(i+j+k)));
}
if(K<=497n*den||K>=498n*den)throw Error("reproducing kernel bound");
// Conditional centered RMS^2 > (931 / (2*10^25))^2 * 900/(48*1728*498).
if(931n**2n*900n*100n**2n <= 4n*216n**2n*48n*1728n*498n)throw Error("RMS scale");
console.log({plus:zp.map(dis),minus:zm.map(dis),perp:perp.map(dis),axial:axial.map(dis),base:base.map(dis),K:Number(K)/Number(den),stdevLower:"2.16e-25"});
