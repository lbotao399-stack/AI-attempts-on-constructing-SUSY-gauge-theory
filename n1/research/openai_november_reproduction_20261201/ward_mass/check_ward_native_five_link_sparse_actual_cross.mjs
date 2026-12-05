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

const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1],[6,0],[6,1],[3,0],[3,1]];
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
 const from=has(t,a,[0,5,6,11,3]),to=has(t+lag,b,[0,5,6,11,3]);
 for(const p of from)for(const q of to)if(p===5||q===5||p===6||q===6)throw Error('source support sees spectator');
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

function relevantMinors(){
 const sets=(order)=>order===0?[[]]:order===1?[[0],[1],[2]]:[[0,1],[0,2],[1,2]];
 const eq=(x,y)=>x.every((a,i)=>a===y[i]);
 const ve=(...j)=>[0,1,2].map(i=>j.filter(a=>a===i).length);
 const z0=[0,0,0],all=[];
 function desc(row,col,dir){
  if(row.length===0)return [[1,0,0,z0]];
  if(row.length===1){
   const i=row[0],j=col[0],v=[[2,0,0,ve(i,j)]];
   if(i===j)v.push([-2,1,0,z0]);
   else{const k=3-i-j;v.push([2*(i===(k+2)%3?1:-1)*dir,0,1,ve(k)]);}
   return v;
  }
  const a=3-row[0]-row[1],b=3-col[0]-col[1];
  return [[(a+b)%2?-4:4,0,0,ve(a,b)]];
 }
 for(let r=0;r<=2;r++)for(let s=0;s<=2;s++)
 for(const J1 of sets(r))for(const K1 of sets(r))for(const J2 of sets(s))for(const K2 of sets(s)){
  const memo=new Map();
  for(const [c,ss,bb,v] of desc(K1,J1,1))for(const [d,tt,ff,w] of desc(K2,J2,-1)){
   const ee=v.map((e,i)=>e+w[i]);if(ee.some(e=>e%2))continue;
   const degree=ee.reduce((a,b)=>a+b,0),w15=degree===0?15:degree===2?5:ee.some(e=>e===4)?3:1;
   const [n,k]=[ss+tt+degree/2,(bb+ff)/2],key=[n,k].join();
   if(k%1)throw Error("forbidden odd b power");
   memo.set(key,(memo.get(key)??0)+c*d*w15);
  }
  const nonzero=Array.from(memo.entries()).filter(([k,c])=>c).map(([k,c])=>[...k.split(',').map(Number),c]);
  if(nonzero.length)all.push({J:[...J1,...J2.map(j=>j+3)],K:[...K1,...K2.map(j=>j+3)],coeff:nonzero});
 }
 return all;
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
  const vv=prep(v), G=mm(6,6,(i,j)=>Math.floor(i/3)===Math.floor(j/3)?rot(vv,i%3,j%3,2*Math.floor(j/3)-1):zero());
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
  for(let j=0;j<7;j++)out[j]=add(out[j],mul(weight,rr[j]));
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

function integrateCase(args){
const val=Array.from({length:7},zero);
if(args.length!==3||args.some((x,i)=>!(i<2?[0,1]:[-1,0,1]).includes(x)))throw Error("usage: node file.mjs pivotRadius otherRadius axisNode");
const [ii,jj,dir]=args,{rs,ws}=isolatedMarks();const q0=sqrt(rs[ii]),src=sqrt(sub(one,rs[ii]));
b=sqrt(rs[jj]);a=sqrt(sub(one,rs[jj]));fv=[a,z,z];
const t=dir?sc(sqrt(lo(3n,5n)),dir):zero(),u0=[mul(src,t),mul(src,sqrt(sub(one,mul(t,t)))),z];
const dat=[];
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

const aw=dir?lo(5n,18n):lo(4n,9n),wt=mul(aw,mul(ws[ii],ws[jj]));
if(wt[0]<=0n||val[6][0]<=0n)throw Error("nonpositive quadrature weight or selected case vacuum");
console.log(JSON.stringify({case:args,axisMinorContractions:axisMinorWeights.length,ext:[String(rn),String(rd)],S:String(S),weight:wt.map(String),raw:val.map(v=>v.map(String)),weighted:val.map(v=>mul(v,wt).map(String)),orientationOffGridChecks:3*7,cofactorSolves:dN*dN+tests.length}));

}

const rn=BigInt(process.argv[2]),rd=BigInt(process.argv[3]);
const b3=lo(rn,rd),a3=sqrt(sub(one,mul(b3,b3))),k3=mul(a3,sqrt(lo(1n,3n)));
const axisNodes=[];
for(let k=0;k<3;k++)for(const signal of [-1,1])axisNodes.push([Array.from({length:3},(_,j)=>j===k?sc(a3,signal):z),lo(1n,15n)]);
for(const i of [-1,1])for(const j of [-1,1])for(const k of [-1,1])axisNodes.push([[sc(k3,i),sc(k3,j),sc(k3,k)],lo(3n,40n)]);

const b32=mul(b3,b3),s32=sub(one,b32);
const axisMinorWeights=relevantMinors().map(({J,K,coeff})=>({J,K,weight:sum(coeff.length,i=>{
 const [n,k,c]=coeff[i];return mul(lo(BigInt(c),15n),mul(pow(s32,n),pow(b32,k)));
})})).filter(({weight})=>weight[0]!==0n||weight[1]!==0n);

const {rs}=isolatedMarks();b=sqrt(rs[1]);a=sqrt(sub(one,rs[1]));fv=[a,z,z];
const q0=sqrt(rs[0]),v=[z,sqrt(sub(one,rs[0])),z];
let checks=0;
for(const c of [0,1]){
 const ap=c?[lo(1n,8n),lo(1n,16n),lo(1n,20n)]:[lo(1n,8n),z,z];
 const bp=c?[lo(1n,24n),z,lo(1n,30n)]:[z,z,lo(1n,17n)];
 const xx=read(q0,v,ap,bp), yy=axisRead(q0,v,ap,bp);
 for(let j=0;j<7;j++){checks++;if(xx[j][0]>yy[j][1]||yy[j][0]>xx[j][1])throw Error("native axis moment/cubature mismatch");}
}
console.log({physicalAPCases:2,axisMinorContractions:axisMinorWeights.length,intervalChecks:checks});
