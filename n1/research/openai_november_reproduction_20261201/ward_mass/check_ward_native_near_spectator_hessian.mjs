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

const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1]];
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

function solve(vectors){const axes=vectors.map(prep);const color=vectors[0].map((x,i)=>mul(x,vectors[1][i])).reduce(add);
  const mat=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>{
    const [a,u,c]=I(i),[b,w,d]=I(j);
    return add(cn(i===j?1:0),tv(axes,0,site[a],u,c,b,w,d));
  }));
  const rhs=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(u=>Array.from({length:dim},(_,i)=>{
    const [a,w,c]=I(i),v=R?u:1-u;
    return mul(vectors[0][c],sum(2,y=>R?sc(transverse(site[a],[r,y]),w===1-v?-2:0):sc(inv(site[a],[r,y])[w][v],u?-1:1)));
  })));
  let det=cn(1);
  for(let i=0;i<dim;i++){
    const pivot=mat[i][i];if(pivot[0]<S/10n)throw Error('unsafe pivot '+pivot);
    det=mul(det,pivot);
    for(let j=i+1;j<dim;j++){
      const f=div(neg(mat[j][i]),pivot);
      for(let k=i+1;k<dim;k++)mat[j][k]=add(mat[j][k],mul(f,mat[i][k]));
      for(let r=0;r<rhs.length;r++)rhs[r][j]=add(rhs[r][j],mul(f,rhs[r][i]));
    }
  }
  for(let k=dim-1;k>=0;k--)for(let r=0;r<rhs.length;r++)rhs[r][k]=div(sub(rhs[r][k],sum(dim-k-1,j=>mul(rhs[r][j+k+1],mat[k][j+k+1]))),mat[k][k]);
  const fac=ldiv(cn(1),8*36*(36**3));
  const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
  cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(u=>{
   let free=zero(),sig=u===0?1:-1, nu=neutral[lag];
   {
    free=mul(color,ldiv(L===R?sc(nu[L?(u===0?1:2):(u===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   }
   const v=L?u:1-u;
   const corr=sc(sum(2,x=>sum(dim,j=>{const [b,w,d]=I(j);return mul(sum(3,k=>mul(vectors[1][k],tv(axes,L,[s,x],v,k,b,w,d))),rhs[2*i+u][j]);})),L?1:sig);
   rows[lag][u][2*L+R]=add(rows[lag][u][2*L+R],sc(mul(mul(sub(free,corr),fac),det),sgn));
  }));
  const fs=(t,u)=>rows[t][u].reduce(add);
  const ef=(t,u)=>add(...rows[t][u].slice(0,2));
  const bf=(t,u)=>add(...rows[t][u].slice(2));
  const tc=[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2));
  const sr=[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2));
  const signP=sub(mul(add(...tc),sub(...sr)),mul(sub(...tc),add(...sr)));
  const center=[fs(12,0),fs(12,1)];
  const dhat=sub(mul(sub(...center),sub(...tc)),mul(add(...center),add(...tc)));
  return {det,rows,tc,sr,signP,dhat,center};
}


const has=(t,mag,pulses)=>{
 const mod=t=>((t%36)+36)%36;
 for(const p of pulses){
  if(mag?mod(t)===p:mod(t+1)===p||mod(t-1)===p)return p;
 }
 return undefined;
};
for(const lag of [11,12,13])for(let t=0;t<36;t++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const from=has(t,a,[0,5,11]),to=has(t+lag,b,[0,5,11]);
 if(from!==undefined&&to!==undefined&&(from===5||to===5))throw Error('source support sees third pulse');
}
const z0=zero(),nonz=x=>x[0]!==0n||x[1]!==0n;
const mp=(x,y)=>nonz(x)&&nonz(y)?mul(x,y):z0;
const ad=(x,y)=>nonz(x)?nonz(y)?add(x,y):x:y;
const jc=a=>[a,z0,z0], jn=a=>jc(cn(a));
const ja=(a,b)=>a.map((e,i)=>ad(e,b[i])), jx=(a,b)=>a.map((e,i)=>ad(e,neg(b[i])));
const jneg=a=>a.map(neg), js=(a,k)=>a.map(v=>nonz(v)?sc(v,k):z0), jd=(a,k)=>a.map(v=>nonz(v)?ldiv(v,k):z0);
const jm=(a,b)=>[mp(a[0],b[0]),ad(mp(a[0],b[1]),mp(a[1],b[0])),ad(ad(mp(a[0],b[2]),mp(a[1],b[1])),mp(a[2],b[0]))];
const jdiv=(a,b)=>{
 const v0=nonz(a[0])?div(a[0],b[0]):z0;
 const n1=ad(a[1],neg(mp(b[1],v0))),v1=nonz(n1)?div(n1,b[0]):z0;
 const n2=ad(ad(a[2],neg(mp(b[1],v1))),neg(mp(b[2],v0))),v2=nonz(n2)?div(n2,b[0]):z0;
 return [v0,v1,v2];
};
const jzero=()=>jc(z0), jSum=(n,f)=>{let a=jzero();for(let i=0;i<n;i++)a=ja(a,f(i));return a};
const jtv=(axes,axis,mag,i,u,c,j,w,d)=>{
 const b=j^1;
 const row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 const fixed=neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2));
 if(j<4)return jc(mul(fixed,rot(axes[j>>1],c,d,j%2?1:-1)));
 const s=(j%2?1:-1);
 const a=3-c-d;
 return [z0,c!==d&&a===axis?sc(fixed,(c===(a+2)%3?1:-1)*s*2):z0,
    c===d&&c!==axis?sc(fixed,-2):z0];
};
function solveJet(vectors,axis){const axes=vectors.map(prep);const color=vectors[0].map((x,i)=>mul(x,vectors[1][i])).reduce(add);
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
const one=cn(1);
const prod=a=>a.reduce(mul,one), plus=a=>a.reduce(add,zero());
const gen=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function logatanh(x){let z=zero(),term=x;for(let k=0;k<90;k++){z=add(z,ldiv(term,2*k+1));term=mul(term,mul(x,x));}return add(sc(z,2),iv(0n,4n));}
const lambda=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),48);
if(lambda[1]>=87n*S)throw Error('unexpected lambda');
const n=320, expTerms=[one];
for(let k=1;k<=n+1;k++)expTerms.push(ldiv(mul(expTerms.at(-1),lambda),k));
const tail=2n*expTerms[n+1][1], expLambda=add(plus(expTerms.slice(0,n+1)),iv(0n,tail));
const exsh=div(one,expLambda);
const J=[one];for(let n=0;n<170;n++)J.push(ldiv(sc(J.at(-1),2*n+1),2*(n+2)));
const m=(p)=>mul(exsh,add(plus(expTerms.slice(0,n+1).flatMap((t,i)=>(i+p)%2?[]:[mul(t,J[(i+p)/2])])),iv(0n,tail)));
const mom=gen(5,j=>m(2*j+1)), z1=m(0), z2=mul(z1,z1);

const tm=gen(4,i=>sub(mom[i],mom[i+1]));
const de=sub(mul(tm[0],tm[2]),mul(tm[1],tm[1]));
const a=div(sub(mul(tm[1],tm[2]),mul(tm[0],tm[3])),de);
const b=div(sub(mul(tm[1],tm[3]),mul(tm[2],tm[2])),de);
const ds=sqrt(sub(mul(a,a),sc(b,4))),x=[ldiv(sub(neg(a),ds),2),ldiv(add(neg(a),ds),2)];
const gap=sub(x[1],x[0]),rw=[div(sub(mul(x[1],tm[0]),tm[1]),gap),div(sub(tm[1],mul(x[0],tm[0])),gap)];
if(x[0][0]<=0n||x[1][1]>=S||rw.some(w=>w[0]<=0n)) throw Error('Gaussian radial validation');
const overlap=(a,b)=>{if(a[0]>b[1]||b[0]>a[1])throw Error('moment mismatch')};
for(let j=0;j<=3;j++)overlap(tm[j],plus(rw.map((w,i)=>mul(w,pow(x[i],j)))));
const h=sqrt(cn(70));
const u0=sqrt(ldiv(sub(cn(35),sc(h,2)),63)),u1=sqrt(ldiv(add(cn(35),sc(h,2)),63));
const w0=ldiv(add(cn(322),sc(h,13)),1800),w1=ldiv(sub(cn(322),sc(h,13)),1800);
const ang=[neg(u1),neg(u0),zero(),u0,u1],aw=[w1,w0,lo(64n,225n),w0,w1];
for(let j=0;j<=9;j++)overlap(j%2?zero():lo(1n,BigInt(j+1)),plus(aw.map((w,i)=>mul(w,pow(ang[i],j)))));
const s=x.map(sqrt),r=x.map(v=>sqrt(sub(one,v)));

const serialize=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v);

{
 const nodes=[[r[0],zero(),zero()],[mul(r[1],ang[1]),mul(r[1],sqrt(sub(one,pow(ang[1],2)))),zero()]];
 const rr=solveJet(nodes,2), pol=gen(6,zero);
 const coeff=[-25,48,-36,16,-3];
 for(let j=0;j<=4;j++)for(const sg of [-1,1]){
  const E=[zero(),zero(),sc(sqrt(lo(BigInt(j),100n)),sg)];
  const f=solve([...nodes,E]);
  [...f.tc,...f.sr,...f.center].forEach((m,k)=>pol[k]=add(pol[k],sc(m,coeff[j])));
 }
 pol.forEach((m,k)=>overlap(rr[k][2],ldiv(sc(m,100),24)));
}

let marks=gen(6,zero),jet2=gen(6,zero);
for(let i=0;i<2;i++)for(let j=0;j<2;j++){
 const an=gen(6,zero),a2=gen(6,zero);
 for(let k=0;k<5;k++){
  const u=ang[k],v=sqrt(sub(one,mul(u,u)));
  const nodes=[[r[i],zero(),zero()],[mul(r[j],u),mul(r[j],v),zero()]];
  const a=solveJet(nodes,0),b=solveJet(nodes,1),c=solveJet(nodes,2);
  for(let k0=0;k0<6;k0++){
   overlap(a[k0][0],b[k0][0]);overlap(a[k0][0],c[k0][0]);
   an[k0]=add(an[k0],mul(a[k0][0],aw[k]));
   a2[k0]=add(a2[k0],mul(ldiv(add(add(a[k0][2],b[k0][2]),c[k0][2]),3),aw[k]));
  }
 }
 const wt=div(mul(rw[i],rw[j]),prod([s[i],s[j],sub(one,x[i]),sub(one,x[j])]));
 for(let c=0;c<6;c++){marks[c]=add(marks[c],mul(wt,an[c]));jet2[c]=add(jet2[c],mul(wt,a2[c]));}
}
const p=(a,b)=>sc(sub(mul(a[1],b[2]),mul(a[0],b[3])),2);
const dd=(a,b)=>sc(add(mul(a[4],b[1]),mul(a[5],b[0])),-2);
const P=p(marks,marks),D=dd(marks,marks),Z=mul(z2,z2);
overlap(P,iv(-10244410365n,-10244410363n));overlap(D,iv(10657459501n,10657459503n));
if(P[0]<-10244410367n||P[1]>-10244410361n||D[0]<10657459499n||D[1]>10657459505n)throw Error('zero jet flat baseline failed');
const H=P=>div(sc(P,2),Z), Hp=H(add(p(marks,jet2),p(jet2,marks))),Hd=H(add(dd(marks,jet2),dd(jet2,marks)));
const row=inv([0,-1],[0,0])[0],dloc=add(row[0],row[1]);
const seaH=sc(mul(dloc,add(one,dloc)),16), P0=div(P,Z),D0=div(D,Z);
const HpDiv=sub(Hp,sc(mul(seaH,P0),2)),HdDiv=sub(Hd,sc(mul(seaH,D0),2));
const check=(ivv,l,h)=>{if(ivv[0]<l||ivv[1]>h)throw Error('Hessian enclosure '+ivv);};
check(Hp,1078879n*10n**15n,1078881n*10n**15n);
check(Hd,-1284416n*10n**15n,-1284412n*10n**15n);
if(HpDiv[1]>=-8n*10n**21n||HdDiv[0]<=8n*10n**21n)throw Error('sea-divided orientation');
console.log(serialize({P,D,normalizedMarks:marks.map(a=>div(a,z2)),HessianMarks:jet2.map(a=>div(sc(a,2),z2)),Hp,Hd,seaH,HpDiv,HdDiv}));
