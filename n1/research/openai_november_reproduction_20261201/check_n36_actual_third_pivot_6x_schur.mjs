// Six actual 60-dimensional N36 cofactor nodes compared with exact reduced 6×6 transfer.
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

const site=[[0,0],[0,1],[11,0],[11,1],[5,0],[5,1],[6,0],[6,1],[7,0],[7,1]];
const inv=(a,b)=>{const [t,x]=a,[s,y]=b; const [gp,gm,g1]=kern[[t-s,x-y]].map(e=>ldiv(e,36**3));return [[gp,g1],[g1,gm]]};
const dim=60;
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
 const from=has(t,a,[0,5,6,7,11]),to=has(t+lag,b,[0,5,6,7,11]);
 for(const p of from)for(const q of to)if(p===5||q===5||p===6||q===6||p===7||q===7)throw Error('source support sees spectator');
}

const one=cn(1), z=zero(), b=lo(399n,401n), a=lo(40n,401n);
const fv=[a,z,z],sv=[z,a,z], plus=x=>x.reduce(add,zero());
const ar3=lo(1n,10n**11n);const third=[iv(-ar3[1],ar3[1]),iv(-ar3[1],ar3[1]),iv(-ar3[1],ar3[1])];
function read(x,u,spec5,spec6,spec7=third){
 const axes=[prep(u),prep(fv),prep(spec5),prep(spec6),prep(spec7)], color=sum(3,k=>mul(u[k],fv[k]));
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


function pref(mag,i,u,j,w){
 const b=j^1,row=mag?Array.from({length:2},(_,z)=>sc(transverse(i,site[b]),z===1-u?2:0)):inv(i,site[b])[u];
 return neg(ldiv(sum(2,z=>sc(row[z],z===w?1:j%2?-1:1)),2));
}
const cy=(i,w,c)=>6*i+3*w+c;
const quo=(a,b)=>{if(b[0]>0n)return div(a,b);if(b[1]<0n)return div(neg(a),neg(b));throw Error("pivot includes zero");};
function linear(A,B){
 let d=one,n=A.length;
 let pp=A.map(r=>r.slice()), rhs=B.map(r=>r.slice());
 for(let i=0;i<n;i++){
  const pivot=pp[i][i];
  if(pivot[0]<=0n&&pivot[1]>=0n)throw Error("unsafe factor pivot");
  d=mul(d,pivot); const rec=quo(one,pivot);
  for(let j=i+1;j<n;j++){const q=mul(neg(pp[j][i]),rec); if(q[0]===0n&&q[1]===0n)continue;
   for(let k=i+1;k<n;k++)pp[j][k]=add(pp[j][k],mul(q,pp[i][k]));
   for(const r of rhs)r[j]=add(r[j],mul(q,r[i])); 
  }
 }
 for(let i=n-1;i>=0;i--){const rec=quo(one,pp[i][i]);for(const r of rhs)r[i]=mul(sub(r[i],sum(n-i-1,k=>mul(pp[i][i+k+1],r[i+k+1]))),rec);}
 return [d,rhs];
}
function alt(x,u,s5,s6,s7){
 const ax=[prep(u),prep(fv),prep(s5),prep(s6),prep(s7)],D1=48,D2=6;
 const old=[...Array(D1).keys()], th=[...Array(D2).keys()];
 const A=old.map(i=>{const [av,h,c]=I(i);return old.map(j=>{const [bv,w,d]=I(j);return add(cn(i===j?1:0),tv(ax,0,site[av],h,c,bv,w,d));});});
 const C=Array.from({length:12},(_,i)=>{const [av,h,c]=I(i+D1);return old.map(j=>{const [bv,w,d]=I(j);return tv(ax,0,site[av],h,c,bv,w,d);});});
 const Gz=th.map(j=>{const bv=8+Math.floor(j/3),d=j%3;return Array.from({length:60},(_,i)=>{const [av,h,c]=I(i);return c===d?pref(0,site[av],h,bv,0):z;});});
 const J=cases.flatMap(([lag,r,s,L,R,sgn])=>[0,1].map(j=>Array.from({length:60},(_,i)=>{
    const [av,w,c]=I(i),v=R?j:1-j;
    return mul(u[c],sum(2,y=>R?sc(transverse(site[av],[r,y]),w===1-v?-2:0):sc(inv(site[av],[r,y])[w][v],j?-1:1)));
 })));
 const [dA,X]=linear(A,[...J,...Gz].map(v=>v.slice(0,D1)));
 const fold=(v)=>th.map(i=>{const j=Math.floor(i/3),d=i%3;return add(v[cy(j,0,d)],sc(v[cy(j,1,d)],j?-1:1));});
 const rows=[...J,...Gz].map((v,j)=>fold(C.map((r,i)=>sub(v[i+D1],sum(D1,k=>mul(r[k],X[j][k]))))));
 const D=th.map(i=>th.map(j=>{const a=Math.floor(i/3),b=Math.floor(j/3);return a===b?rot(ax[4],i%3,j%3,a?1:-1):z;}));
 const S=th.map(i=>th.map(j=>add(cn(i===j?1:0),sum(D2,k=>mul(rows[12+k][i],D[k][j])))));
 const [dS,Y]=linear(S,rows.slice(0,12));const det=mul(dA,dS);
 const ev=Y.map(v=>D.map(r=>sum(D2,j=>mul(r[j],v[j]))));
 const U=X.slice(0,12).map((u,i)=>u.map((m,j)=>sub(m,sum(D2,k=>mul(X[12+k][j],ev[i][k])))));
 const color=sum(3,k=>mul(u[k],fv[k]));
 const fac=ldiv(mul(x,b),8*36*(36**3)), vf=mul(det,fac), out=Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
 cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(w=>{
  let sig=w===0?1:-1,nu=neutral[lag];
  const free=mul(color,ldiv(L===R?sc(nu[L?(w===0?1:2):(w===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
  const v=L?w:1-w;
  const ca=sum(2,x=>sum(D1,j=>{const [b,q,d]=I(j);return mul(sum(3,k=>mul(fv[k],tv(ax,L,[s,x],v,k,b,q,d))),U[2*i+w][j]);}));
  const cz=sum(2,x=>sum(D2,j=>mul(mul(fv[j%3],pref(L,[s,x],v,8+Math.floor(j/3),0)),ev[2*i+w][j])));
  const corr=sc(add(ca,cz),L?1:sig);
  out[lag][w][2*L+R]=add(out[lag][w][2*L+R],sc(mul(sub(free,corr),vf),sgn));
 }));
 const ef=(t,w)=>add(...out[t][w].slice(0,2)), bf=(t,w)=>add(...out[t][w].slice(2));
 return [...[0,1].map(w=>ldiv(sub(ef(13,w),ef(11,w)),2)),...[0,1].map(w=>ldiv(sub(sub(bf(13,w),ef(13,w)),sub(bf(11,w),ef(11,w))),2)),...out[12].map(plus),det];
}
let checks=0,maxw=0n;
for(const triple of [
 [[1,0,0],[0,0,0],[0,0,0]],[[2,-1,1],[1,-4,3],[2,4,-1]],[[2,2,2],[3,1,2],[-1,2,1]],[[0,0,0],[0,-6,0],[-4,2,1]],[[1,4,2],[-2,-2,3],[-1,-2,4]],[[5,0,0],[0,5,0],[0,0,5]]
]){
 const Q=triple.map(v=>v.map(x=>lo(BigInt(x),11n))),aa0=[a,z,z];
 const R0=read(b,aa0,...Q),R1=alt(b,aa0,...Q);
 for(let i=0;i<7;i++){if(R0[i][1]<R1[i][0]||R0[i][0]>R1[i][1])throw Error("native 6×6 Schur mismatch at "+checks);checks++;maxw=max([maxw,R0[i][1]-R0[i][0],R1[i][1]-R1[i][0]]);}
}
console.log({checks,maxWidth:Number(maxw)/Number(S)});
