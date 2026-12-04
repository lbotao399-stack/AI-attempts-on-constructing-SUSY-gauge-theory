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
const dim=24;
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
 if(j<4)return jc(mul(fixed,rot(axes[j>>1],c,d,j%2?1:-1)));
 const s=(j%2?1:-1),a=3-c-d, v=c!==d&&a===axis?sc(fixed,(c===(a+2)%3?1:-1)*s*2):z0;
 return [z0,j<6?v:z0,j>=6?v:z0,z0];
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

const one=cn(1),plus=a=>a.reduce(add,zero());
const b=lo(399n,401n), v=lo(40n,401n), fv=[v,zero(),zero()];
const h0=Array.from({length:6},(_,i)=>lo(BigInt(i+1),8n));
const h1=Array.from({length:6},(_,i)=>lo(BigInt(i+1),12n));
function read(x,y){
 const rad=sub(sub(one,mul(x,x)),mul(y,y));
 const fv0=[y,sqrt(rad),zero()], vol=mul(x,b);
 const six=solveJet([fv0,fv],0).map(e=>mul(e[0],vol));
 const sea=solveJet([fv0,fv],0,true)[0];
 return [...six,sea];
}
const key=(i,j)=>i+','+j;
const pair=k=>k.split(',').map(Number);
const append=(p,k,v)=>p.set(k,add(p.get(k)??zero(),v));
const pmul=(p,q)=>{const v=new Map();for(const [k,a] of p)for(const [l,b] of q){const [i,j]=pair(k),[e,f]=pair(l);append(v,key(i+e,j+f),mul(a,b));}return v;};
const peval=(p,x,y)=>plus(Array.from(p,([k,v])=>{const [i,j]=pair(k);return mul(v,mul(pow(x,i),pow(y,j)));}));
const rawA=Array.from({length:7},()=>new Map()), rawB=Array.from({length:7},()=>new Map());
const u=h0.map(e=>mul(e,e)),w=h1.map(e=>mul(e,e));
const Pone=()=>new Map([['0,0',one]]);
const product=(U,W,i,j)=>{
 let p=Pone();
 for(let a=0;a<i;a++)p=pmul(p,new Map([['0,0',neg(U[a])],['1,0',one]]));
 for(let a=0;a<j;a++)p=pmul(p,new Map([['0,0',neg(W[a])],['0,1',one]]));
 return p;
};
function interp(P,i,j,c,basis){const z=peval(basis,u[i],w[j]);if(z[0]<=0n)throw Error("bad Newton node");
 let d=div(sub(c,peval(P,u[i],w[j])),z);for(const [k,v] of basis)append(P,k,mul(d,v));}
for(let h=0;h<=5;h++)for(let i=0;i<=h;i++){
 const j=h-i, x=h0[i],y=h1[j], p=read(x,y), q=read(x,neg(y)),basis=product(u,w,i,j);
 for(let k=0;k<7;k++){
  if(h<=(k===6?4:5))interp(rawA[k],i,j,ldiv(add(p[k],q[k]),2),basis);
  if(h<=(k===6?3:4))interp(rawB[k],i,j,div(ldiv(sub(p[k],q[k]),2),mul(x,y)),basis);
 }
}
const rows=rawA.map((a,k)=>new Map([...Array.from(a,([v,c])=>{const [i,j]=pair(v);return[key(2*i,2*j),c]}),...Array.from(rawB[k],([v,c])=>{const [i,j]=pair(v);return[key(2*i+1,2*j+1),c]})]));
for(const [x_,y_] of [[11,4],[8,-6],[10,6],[13,-4]]){
 const x=lo(BigInt(x_),15n),y=lo(BigInt(y_),17n), trueRows=read(x,y);
 rows.forEach((row,k)=>{const v=peval(row,x,y);if(v[0]>trueRows[k][1]||v[1]<trueRows[k][0])throw Error("heldout "+k+" "+x_+" "+v+" "+trueRows[k]);});
}
function logatanh(x){let z=zero(),term=x;for(let k=0;k<90;k++){z=add(z,ldiv(term,2*k+1));term=mul(term,mul(x,x));}return add(sc(z,2),iv(0n,4n));}
const H=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),48);
function make(H){
 if(H[1]>=87n*S)throw Error("tilt");
 const n=352,E=[one];
 for(let i=1;i<=n+1;i++)E.push(ldiv(mul(E.at(-1),H),i));
 const tail=iv(0n,2n*E[n+1][1]), ex=div(one,add(plus(E.slice(0,n+1)),tail));
 const M=new Map(), Q=new Map();
 const mom=(i,j)=>{if(i%2||j%2)return zero();const k=key(i,j);if(Q.has(k))return Q.get(k);
  let a=j===0?(i===0?one:ldiv(sc(mom(i-2,0),i-1),i+2)):ldiv(sc(mom(i,j-2),j-1),i+j+2);Q.set(k,a);return a;};
 return (i,j)=>{if(j%2)return zero();const k=key(i,j);if(!M.has(k))M.set(k,mul(ex,add(plus(E.slice(0,n+1).flatMap((e,t)=>(t+i)%2?[]:[mul(e,mom(t+i,j))])),i%2?iv(-tail[1],tail[1]):tail)));return M.get(k);};
}
const mom=make(H),Z=mom(0,0),Q=make(ldiv(H,2))(0,0);
const absSum=p=>Array.from(p.values()).reduce((a,b)=>a+max(b.map(v=>v>0n?v:-v)),0n);
const integrate=p=>plus(Array.from(p,([k,v])=>mul(v,mom(...pair(k)))));
const lams=[10n**13n,10n**13n,10n**13n,10n**13n,10n**13n,10n**13n,1n];
const out=rows.map((p,k)=>{
 const scale=iv(absSum(p)); if(scale[0]<=0n)throw Error('zero envelope row');
 const scaled=new Map(Array.from(p,([k,v])=>[k,div(v,scale)]));
 const p2=pmul(scaled,scaled), p4=pmul(p2,p2);
 const a=div(integrate(p2),Z), b=div(integrate(p4),Z), zlo=div(mul(a,sqrt(a)),sqrt(b));
 const s=sqrt(div(sub(a,b),sub(one,a))), zhi=div(add(a,s),add(one,s));
 return {scale,a,b,zlo,zhi,mu:div(integrate(p),Z), w:iv(scale[0]*lams[k])};
});
const B=plus(out.map(e=>e.w)), pref=div(Z,mul(B,Q));
const L=mul(pref,plus(out.map(e=>mul(e.w,e.zlo)))), U=mul(pref,plus(out.map(e=>mul(e.w,e.zhi))));
const ms=out.map(e=>e.mu);
const P=sc(sub(mul(ms[1],ms[2]),mul(ms[0],ms[3])),2),D=sc(add(mul(ms[4],ms[1]),mul(ms[5],ms[0])),-2);
const certify=(v,l,r,d)=>{ if(v[0]*d<=l*S || v[1]*d>=r*S)throw Error('directed interval '+v); };
certify(L,7374262262n,7374262263n,10n**11n);certify(U,8578930486n,8578930487n,10n**11n);
certify(P,-8704970n,-8704967n,10n**58n);certify(D,9055947n,9055951n,10n**58n);
const damping=rows.slice(0,6).map((p,j)=>{
 const even=new Map([...p].filter(([k])=>pair(k)[1]%2===0));
 const u=integrate(even), raw=integrate(p);
 if(u[0]>raw[1]||raw[0]>u[1])throw Error("opposite parity did not integrate to zero");
 const a=out[j].a, S_j=out[j].scale;
 const scale2=mul(S_j,S_j),full=mul(a,mul(scale2,Z)),v=integrate(pmul(even,even));
 if(v[0]<=0n)throw Error("projected second moment");
 const ratio=sqrt(div(v,full));
 certify(ratio,287n,416n,10n**14n);
 return ratio;
});
const dis=x=>x.map(v=>Number(v)/Number(S));
console.log({damping:damping.map(dis),L:dis(L),U:dis(U),out:out.map(o=>Object.fromEntries(Object.entries(o).map(([k,x])=>[k,dis(x)]))),P:dis(P),D:dis(D)});
