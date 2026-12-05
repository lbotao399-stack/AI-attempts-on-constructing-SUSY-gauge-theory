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

const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1],[6,0],[6,1],[4,0],[4,1]];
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
const tf=(mag,i,u,j,w)=>{
 const b=j^1;
 const row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 return neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2));
};

const tv=(axes,mag,i,u,c,j,w,d)=>mul(tf(mag,i,u,j,w),rot(axes[j>>1],c,d,j%2?1:-1));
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
 const from=has(t,a,[0,4,5,6,11]),to=has(t+lag,b,[0,4,5,6,11]);
 for(const p of from)for(const q of to)if([4,5,6].includes(p)||[4,5,6].includes(q))throw Error('source support sees spectator');
}

const one=cn(1), z=zero(); let b,a,fv; const plus=x=>x.reduce(add,zero());

const mm=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const tr=M=>mm(M[0].length,M.length,(i,j)=>M[j][i]);
const mix=(A,B)=>mm(A.length,B[0].length,(i,j)=>sum(B.length,k=>mul(A[i][k],B[k][j])));
function elim(H,rhs){
 const n=H.length;let det=one;
 for(let i=0;i<n;i++){
  if(H[i][i][0]<S/10n)throw Error("unsafe Schur pivot");
  det=mul(det,H[i][i]);const irec=div(one,H[i][i]);
  for(let j=i+1;j<n;j++){
   const f=mul(neg(H[j][i]),irec);
   if(f[0]===0n&&f[1]===0n)continue;
   for(let k=i+1;k<n;k++)H[j][k]=add(H[j][k],mul(f,H[i][k]));
   for(let p=0;p<rhs.length;p++)rhs[p][j]=add(rhs[p][j],mul(f,rhs[p][i]));
  }
 }
 for(let i=n-1;i>=0;i--){
  const irec=div(one,H[i][i]);
  for(let p=0;p<rhs.length;p++)rhs[p][i]=mul(sub(rhs[p][i],sum(n-i-1,j=>mul(rhs[p][i+j+1],H[i][i+j+1]))),irec);
 }
 return det;
}

function traceAverage(X,weights){
 const gradient=mm(6,6,zero);let C0=zero();
 for(const {J,K,weight} of weights){
  const n=J.length;
  if(!n){C0=add(C0,weight);continue;}
  const cc=(rows,cols)=>{
   if(rows.length===0)return one;
   if(rows.length===1)return X[rows[0]][cols[0]];
   if(rows.length===2)return sub(mul(X[rows[0]][cols[0]],X[rows[1]][cols[1]]),mul(X[rows[0]][cols[1]],X[rows[1]][cols[0]]));
   return sum(cols.length,i=>sc(mul(X[rows[0]][cols[i]],cc(rows.slice(1),cols.filter((_,j)=>i!==j))),i%2?-1:1));
  };
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const a=J[i],b=K[j],v=sc(mul(weight,cc(J.filter((_,k)=>k!==i),K.filter((_,k)=>k!==j))),(i+j)%2?-1:1);
    gradient[a][b]=add(gradient[a][b],v);
    if(i===0)C0=add(C0,mul(v,X[a][b]));
  }
 }
 return [C0,gradient];
}

function read(x,u,spec5,spec6){
 const axes=[prep(u),prep(fv),prep(spec5),prep(spec6)],color=sum(3,j=>mul(u[j],fv[j]));
 const blocks=(ri,cj)=>{const [av,,c]=I(ri),[bv,w,d]=I(cj);
  const f=h=>bv<8?tv(axes,0,site[av],h,c,bv,w,d):c===d?tf(0,site[av],h,bv,w):zero();
  return add(f(0),sc(f(1),eta(av)));};
 const A=mm(24,24,(i,j)=>add(cn(i===j?1:0),blocks(i,j))),C=mm(24,6,(i,j)=>blocks(i,j+24)),
       D=mm(6,24,(i,j)=>blocks(i+24,j)),E=mm(6,6,(i,j)=>blocks(i+24,j+24));
 const raw=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(mark=>({
   lag,L,R,sgn,mark,sig:mark===0?1:-1,r,s
 })));
 function sr(o,i){const [av,,c]=I(i),v=o.R?o.mark:1-o.mark;
  const rr=h=>sum(2,a=>o.R?sc(transverse(site[av],[o.r,a]),h===1-v?-2:0):sc(inv(site[av],[o.r,a])[h][v],o.mark?-1:1));
  return mul(u[c],add(rr(0),sc(rr(1),eta(av))));
 }
 function tl(o,j){const [bv,w,d]=I(j),v=o.L?o.mark:1-o.mark;
  return sc(sum(2,a=>bv<8?sum(3,k=>mul(fv[k],tv(axes,o.L,[o.s,a],v,k,bv,w,d))):mul(fv[d],tf(o.L,[o.s,a],v,bv,w))),o.L?1:o.sig);
 }
 function free(o){const nu=neutral[o.lag];return mul(color,ldiv(o.R===o.L?
  sc(nu[o.L?(o.mark===0?1:2):(o.mark===0?0:3)],o.L?4:1):sc(nu[4],2*o.sig*(o.L?1:-1)),36**3));}
 const rhs=[...tr(C),...raw.map(o=>Array.from({length:24},(_,i)=>sr(o,i)))];
 const det0=elim(A,rhs);
 const AIC=tr(rhs.slice(0,6)),AIR=tr(rhs.slice(6));
 const X=mm(6,6,(i,j)=>sub(E[i][j],sum(24,k=>mul(D[i][k],AIC[k][j]))));
 const YY=mm(raw.length,6,(i,j)=>sub(sr(raw[i],j+24),sum(24,k=>mul(D[j][k],AIR[k][i]))));
 const TA=mm(raw.length,24,(i,j)=>tl(raw[i],j));
 const hh=mm(raw.length,6,(i,j)=>sub(tl(raw[i],j+24),sum(24,k=>mul(TA[i][k],AIC[k][j]))));
 const gamma=raw.map((o,i)=>sub(free(o),sum(24,k=>mul(TA[i][k],AIR[k][i]))));
 const fac0=ldiv(mul(x,b),8*36*(36**3)),[B0,grad]=traceAverage(X,axisMinorWeights),dv=mul(det0,fac0);
 const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
 raw.forEach((o,i)=>{
   const dot=sum(6,a=>sum(6,b=>mul(grad[a][b],mul(YY[i][a],hh[i][b]))));
   const d=sc(mul(dv,sub(mul(gamma[i],B0),dot)),o.sgn);
   rows[o.lag][o.mark][2*o.L+o.R]=add(rows[o.lag][o.mark][2*o.L+o.R],d);
 });
 const ef=(t,u)=>add(...rows[t][u].slice(0,2)), bf=(t,u)=>add(...rows[t][u].slice(2));
 return [...[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2)),...[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2)),...rows[12].map(plus),mul(det0,B0)];
}
function axisRead(x,u,spec5,spec6){
 const axes=[prep(u),prep(fv),prep(spec5),prep(spec6)],color=sum(3,j=>mul(u[j],fv[j]));
 const blocks=(ri,cj)=>{const [av,,c]=I(ri),[bv,w,d]=I(cj);
  const f=h=>bv<8?tv(axes,0,site[av],h,c,bv,w,d):c===d?tf(0,site[av],h,bv,w):zero();
  return add(f(0),sc(f(1),eta(av)));};
 const A=mm(24,24,(i,j)=>add(cn(i===j?1:0),blocks(i,j))),C=mm(24,6,(i,j)=>blocks(i,j+24)),
       D=mm(6,24,(i,j)=>blocks(i+24,j)),E=mm(6,6,(i,j)=>blocks(i+24,j+24));
 const raw=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(mark=>({
   lag,L,R,sgn,mark,sig:mark===0?1:-1,r,s
 })));
 function sr(o,i){const [av,,c]=I(i),v=o.R?o.mark:1-o.mark;
  const rr=h=>sum(2,a=>o.R?sc(transverse(site[av],[o.r,a]),h===1-v?-2:0):sc(inv(site[av],[o.r,a])[h][v],o.mark?-1:1));
  return mul(u[c],add(rr(0),sc(rr(1),eta(av))));
 }
 function tl(o,j){const [bv,w,d]=I(j),v=o.L?o.mark:1-o.mark;
  return sc(sum(2,a=>bv<8?sum(3,k=>mul(fv[k],tv(axes,o.L,[o.s,a],v,k,bv,w,d))):mul(fv[d],tf(o.L,[o.s,a],v,bv,w))),o.L?1:o.sig);
 }
 function free(o){const nu=neutral[o.lag];return mul(color,ldiv(o.R===o.L?
  sc(nu[o.L?(o.mark===0?1:2):(o.mark===0?0:3)],o.L?4:1):sc(nu[4],2*o.sig*(o.L?1:-1)),36**3));}
 const rhs=[...tr(C),...raw.map(o=>Array.from({length:24},(_,i)=>sr(o,i)))];
 const det0=elim(A,rhs);
 const AIC=tr(rhs.slice(0,6)),AIR=tr(rhs.slice(6));
 const X=mm(6,6,(i,j)=>sub(E[i][j],sum(24,k=>mul(D[i][k],AIC[k][j]))));
 const YY=mm(raw.length,6,(i,j)=>sub(sr(raw[i],j+24),sum(24,k=>mul(D[j][k],AIR[k][i]))));
 const TA=mm(raw.length,24,(i,j)=>tl(raw[i],j));
 const hh=mm(raw.length,6,(i,j)=>sub(tl(raw[i],j+24),sum(24,k=>mul(TA[i][k],AIC[k][j]))));
 const gamma=raw.map((o,i)=>sub(free(o),sum(24,k=>mul(TA[i][k],AIR[k][i]))));
 const out=Array.from({length:7},zero),fac0=ldiv(mul(x,b),8*36*(36**3));
 for(const [v,weight] of axisNodes){
  const vv={p:v.slice(1),r:sqnorm(v.slice(1)),s:v[0]}, G=mm(6,6,(i,j)=>Math.floor(i/3)===Math.floor(j/3)?rot(vv,i%3,j%3,2*Math.floor(j/3)-1):zero());
  const S0=mix(X,G), hh1=mix(hh,G);
  for(let j=0;j<6;j++)S0[j][j]=add(S0[j][j],one);
  const pp=YY.map(r=>r.slice()),det=mul(det0,elim(S0,pp)),vf=mul(det,fac0);
  const rows=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
  raw.forEach((o,i)=>{
   const d=sc(mul(vf,sub(gamma[i],sum(6,k=>mul(hh1[i][k],pp[i][k])))),o.sgn);
   rows[o.lag][o.mark][2*o.L+o.R]=add(rows[o.lag][o.mark][2*o.L+o.R],d);
  });
  const ef=(t,u)=>add(...rows[t][u].slice(0,2)), bf=(t,u)=>add(...rows[t][u].slice(2));
  const rr=[...[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2)),...[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2)),...rows[12].map(plus),det];
  if(boundActive)for(let j=0;j<7;j++)boundMax[j]=max([boundMax[j],...rr[j].map(x=>x<0n?-x:x)]);
  const wt=phaseActive?mul(weight,phaseEval(v,phaseActive)):weight; for(let j=0;j<7;j++)out[j]=add(out[j],mul(wt,rr[j]));
 }
 return out;
}

function logatanh(x){
 let t=x,acc=cn(0),sq=mul(x,x);
 for(let k=0;k<136;k++){acc=add(acc,ldiv(t,2*k+1));t=mul(t,sq);}
 return add(sc(acc,2),iv(0n,4n));
}
const beta=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),8);
if(beta[0]<14n*S||beta[1]>15n*S)throw Error("beta calibration");

function radialDerivative(t,d){
 const factorial=[1,2,6,24,120,720,5040][d];
 let f=lo(1n,BigInt(4**d*factorial)),y=f;
 const C=220;
 for(let n=0;n<C;n++){f=ldiv(mul(f,t),4*(n+1)*(n+d+2));y=add(y,f);}
 if(2n*t[1]>=BigInt(4*(C+2)*(C+d+3))*S)throw Error("radial derivative tail");
 const t1=ldiv(mul(f,t),4*(C+1)*(C+d+2));return add(y,iv(0n,2n*t1[1]));
}
const sqp=x=>{const ab=iv(x[0]>=0n?x[0]:x[1]<=0n?-x[1]:0n,max(x.map(y=>y<0n?-y:y)));return mul(ab,ab);};
function actualMoments(h){
 const T=plus(h.map(sqp)),d=Array.from({length:7},(_,j)=>radialDerivative(T,j)),memo=new Map();
 function moment(e){
  const key=e.join(","),a=memo.get(key);if(a)return a;
  const vec=e.flatMap((k,i)=>Array(k).fill(i)),m=vec.length;
  function walk(v,p,u){
   if(!v.length)return sc(mul(u,d[m-p]),2**(m-p));
   const [i,...vs]=v;let t=walk(vs,p,mul(u,h[i]));
   for(let j=0;j<vs.length;j++)if(vs[j]===i)t=add(t,walk(vs.filter((_,k)=>j!==k),p+1,u));
   return t;
  }
  const z=div(walk(vec,0,one),d[0]);memo.set(key,z);return z;
 }
 return moment;
}
let phaseActive=null,boundActive=false,boundMax=[];
function phaseCoeffs(h,i){
 const T=plus(h.map(sqp));
 const e=h.map((_,j)=>j===i?h[0]:j===0?neg(h[i]):z);
 return h.flatMap((x,i)=>e.map((y,j)=>[div(mul(x,y),T),i,j]));
}
function phaseEval(v,p){return plus(p.map(([c,i,j])=>mul(c,mul(v[i],v[j]))))}
function nonIsotropic(h,phase=null){
 const base=actualMoments(h);
 const moment=phase?(e)=>plus(phase.map(([c,i,j])=>mul(c,base(e.map((x,k)=>x+(k===i?1:0)+(k===j?1:0)))))):base,ci=[0,1,2];
 const sets=[[],[0],[1],[2],[0,1],[0,2],[1,2]],P=sets.flatMap(K=>sets.filter(J=>J.length===K.length).map(J=>[K,J]));
 const v=(...indices)=>[0,1,2,3].map(i=>indices.filter(q=>q===i).length);
 function desc(K,J,dir){
  if(!K.length)return [[1,[0,0,0,0]]];
  if(K.length===2){const i=3-K[0]-K[1],j=3-J[0]-J[1];return [[4*(-1)**(i+j),v(i+1,j+1)]];}
  const i=K[0],j=J[0],r=[[2,v(i+1,j+1)]];
  if(i===j)for(const c of ci)r.push([-2,v(c+1,c+1)]);
  else {const k=3-i-j;r.push([2*(i===(k+2)%3?1:-1)*dir,v(0,k+1)]);}
  return r;
 }
 const out=[];
 for(const [K,J] of P)for(const [L,T] of P){
  const k=K.concat(L.map(x=>x+3)),j=J.concat(T.map(x=>x+3));let weight=z;
  for(const [x,e] of desc(K,J,-1))for(const [y,f] of desc(L,T,1))weight=add(weight,sc(moment(e.map((r,i)=>r+f[i])),x*y));
  if(weight[0]!==0n||weight[1]!==0n)out.push({J:j,K:k,weight});
 }
 return out;
}
function Gauss2(h){
 const J=380,e=[one];for(let j=1;j<=J+1;j++)e.push(ldiv(mul(e.at(-1),h),j));
 if(2n*h[1]>=BigInt(J+2)*S)throw Error("exact vp tail");
 const t=iv(0n,2n*e[J+1][1]), b=[one];
 for(let j=1;j<=J/2+4;j++)b.push(ldiv(sc(b.at(-1),2*j-1),2*(j+1)));
 const m=[0,1,2,3].map(k=>add(e.slice(0,J+1).reduce((a,v,j)=>j%2?a:add(a,mul(v,b[(j>>1)+k])),z),t));
 const a=m.map(x=>div(x,m[0])), D=sub(a[2],mul(a[1],a[1]));
 const sm=div(sub(a[3],mul(a[1],a[2])),D),pr=div(sub(mul(a[1],a[3]),mul(a[2],a[2])),D);
 const delta=sqrt(sub(mul(sm,sm),sc(pr,4))),x=ldiv(sub(sm,delta),2),y=ldiv(add(sm,delta),2);
 const w=div(sub(y,a[1]),sub(y,x)),v=sub(one,w);
 if(x[0]<=0n||y[1]>=S||x[1]>=y[0]||w[0]<=0n||v[0]<=0n)throw Error("bad rotated radial nodes or weights");
 for(let k=0;k<4;k++){
  const r=add(mul(w,pow(x,k)),mul(v,pow(y,k)));if(r[0]>a[k][1]||r[1]<a[k][0])throw Error("bad rotated Gauss moment");
 }
 return [[x,w],[y,v]];
}
function qmul(x,y){
 const cross=i=>sub(mul(x[1+(i+1)%3],y[1+(i+2)%3]),mul(x[1+(i+2)%3],y[1+(i+1)%3]));
 return [sub(mul(x[0],y[0]),sum(3,i=>mul(x[1+i],y[1+i]))), ...[0,1,2].map(i=>add(add(mul(y[0],x[i+1]),mul(x[0],y[i+1])),cross(i)))];
}
function nonIsotropicQuad(h){
 const m=sqrt(plus(h.map(sqp))), q=h.map(v=>div(v,m)), out=[];
 for(const [r,w] of Gauss2(m)){
  const u=sqrt(sub(one,r)),b=sqrt(r),v=mul(u,sqrt(lo(1n,3n))),w2=mul(u,sqrt(lo(1n,2n)));
  for(let k=0;k<3;k++)for(const e of [-1,1])
   out.push([qmul(q,[b,...[0,1,2].map(i=>i===k?sc(u,e):z)]),ldiv(w,21)]);
  for(let k=0;k<3;k++)for(const e of [-1,1])for(const f of [-1,1])
   out.push([qmul(q,[b,...[0,1,2].map(i=>i===k?z:sc(w2,i===(k+1)%3?e:f))]),mul(w,lo(4n,105n))]);
  for(const i of [-1,1])for(const j of [-1,1])for(const k of [-1,1])
   out.push([qmul(q,[b,sc(v,i),sc(v,j),sc(v,k)]),mul(w,lo(9n,280n))]);
 }
 return out;
}
function nodes600(){
 const out=[],half=ldiv(one,2),phi=ldiv(add(one,sqrt(cn(5))),2),phiM=sub(phi,one),base=[z,half,ldiv(phi,2),ldiv(phiM,2)];
 const put=a=>{const lead=a.find(x=>x[0]!==0n||x[1]!==0n);if(lead[0]>0n)out.push([a,lo(1n,60n)]);};
 for(let i=0;i<4;i++)for(let t of [-1,1])put([0,1,2,3].map(j=>i===j?cn(t):z));
 for(let i of [-1,1])for(let j of [-1,1])for(let k of [-1,1])for(let l of [-1,1])put([i,j,k,l].map(t=>sc(half,t)));
 const perms=a=>a.length?a.flatMap((v,j)=>perms(a.filter((_,i)=>i!==j)).map(p=>[v,...p])):[[]];
 for(const p of perms([0,1,2,3]).filter(p=>p.reduce((s,x,i)=>s+p.slice(i+1).filter(y=>x>y).length,0)%2===0))
  for(let i of [-1,1])for(let j of [-1,1])for(let k of [-1,1]){const t=[1,i,j,k];put(p.map(x=>sc(base[x],t[x])))}
 if(out.length!==60)throw Error("bad 600-cell quotient");
 return out;
}
b=lo(399n,401n);a=lo(40n,401n);fv=[a,z,z];
let checks=0,axisNodes=[],axisMinorWeights=[],records=[];
const ds=w=>w.map(v=>Number(v)/1e120);
for(const k of [0,1]){
 const Y=k?[lo(2n,13n),lo(1n,19n),lo(-1n,21n)]:[lo(1n,8n),lo(1n,17n),lo(1n,24n)];
 const Z=k?[lo(-1n,20n),lo(1n,30n),lo(1n,25n)]:[lo(1n,22n),lo(-1n,14n),lo(1n,26n)];
 const pY=prep(Y),hh=[add(sc(beta,5),mul(beta,pY.s)),...Y.map(x=>mul(beta,x))];
 axisNodes=nonIsotropicQuad(hh);
 if(axisNodes.length!==52)throw Error("bad independent cubature size");
 const U=k?[z,a,z]:[a,z,z];
 phaseActive=null;axisMinorWeights=nonIsotropic(hh);
 const I=read(b,U,Y,Z),I2=axisRead(b,U,Y,Z);
 const oldNodes=axisNodes;
 axisNodes=nodes600();boundMax=Array.from({length:7},()=>0n);boundActive=true;axisRead(b,U,Y,Z);
 boundActive=false;axisNodes=oldNodes;records.push({physicalCase:k,uniformMaxBound:boundMax.map(String),uniformSupBound:boundMax.map(x=>String(6n*x))});
 for(let j=0;j<7;j++){checks++;if(I[j][0]>I2[j][1]||I2[j][0]>I[j][1])throw Error("unmarked native mismatch");}
 for(let d=1;d<=3;d++){
  phaseActive=phaseCoeffs(hh,d);axisMinorWeights=nonIsotropic(hh,phaseActive);
  const B=read(b,U,Y,Z),B2=axisRead(b,U,Y,Z);
  for(let j=0;j<7;j++){checks++;if(B[j][0]>B2[j][1]||B2[j][0]>B[j][1])throw Error("degree6 native mismatch "+j+" "+ds(B[j])+" "+ds(B2[j]));}
  const C=B.slice(0,6).map((x,j)=>sub(mul(x,I[6]),mul(B[6],I[j])));
  if(I[6][0]<=0n)throw Error("invalid positive vacuum denominator");
  const Q=C.map(y=>div(y,mul(I[6],I[6])));
  records.push({physicalCase:k,axis:d,I:I.map(ds),B:B.map(ds),C:C.map(ds),signedPhysicalSlope:Q.map(ds),rawI:I.map(r=>r.map(String)),rawB:B.map(r=>r.map(String)),rawQ:Q.map(r=>r.map(String)),scale:String(S)});
 }
}
console.log(JSON.stringify({actualNativeCases:2,intervalChecks:checks,quadratureNodes:52,records}));
