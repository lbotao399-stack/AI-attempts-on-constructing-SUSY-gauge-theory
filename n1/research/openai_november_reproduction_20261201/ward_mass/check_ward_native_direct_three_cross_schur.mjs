// Standalone native N36 real bare-mass four-link raw signed Ward intervals.
const mnum=BigInt(process.argv[2]),mden=BigInt(process.argv[3]);
if(mden<=0n||2n*mnum < -mden || 2n*mnum > mden)throw Error('mass outside verified free-branch form');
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
 const s12=mul(s1,s1), st=add(mul(s2,s2),mul(s3,s3)), w=sub(lo(4n*mden+mnum,mden),add(add(c1,c2),c3)), ww=add(add(add(mul(w,w),cn(1)),s12),st);
 const a0=sub(ww,sc(w,2)),v0=add(ww,sc(w,2));
 const z=sqrt(mul(iv(a0[0]<0n?0n:a0[0],a0[1]),v0));
 const r=div(sc(w,2),add(ww,z));
 const rp=[cn(1)], pre=[zero()];
 for(let j=0;j<N;j++){pre.push(add(pre[j],rp[j]));rp.push(mul(rp[j],r));}
 const coef=div(add(cn(1),div(z,v0)),mul(add(ww,z),add(cn(1),rp[N])));
 const H=(t)=>{const j=Math.floor(t/N),k=t-j*N;return sc(mul(coef,sub(pre[N-k],pre[k])),j%2?-1:1);};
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

const one=cn(1), z=zero(); let b,a,fv; const plus=x=>x.reduce(add,zero());
function logatanh(x){
 let t=x,acc=cn(0),sq=mul(x,x);
 for(let k=0;k<136;k++){acc=add(acc,ldiv(t,2*k+1));t=mul(t,sq);}
 return add(sc(acc,2),iv(0n,4n));
}
const beta=sc(add(logatanh(lo(1n,5n)),sc(logatanh(lo(1n,3n)),2)),8);
if(beta[0]<14n*S||beta[1]>15n*S)throw Error("beta calibration");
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


const Z=Array.from({length:6},(_,i)=>i),id6=Z.map(i=>Z.map(j=>cn(i===j?1:0)));
const con=(a,b)=>a.reduce((z,v,i)=>add(z,mul(v,b[i])),zero());
const mv=(A,b)=>A.map(r=>con(r,b));
const mm=(A,B)=>A.map(r=>Z.map(j=>con(r,B.map(v=>v[j]))));
const trace=A=>A.reduce((z,r,i)=>add(z,r[i]),zero());
const same=(q,a)=>q[0]<=a*S&&a*S<=q[1];
function invert(A){
 const n=A.length,B=A.map((r,i)=>r.concat(id6[i]));let d=one;
 for(let i=0;i<n;i++){
   if(B[i][i][0]<=0n)throw Error("local pivot");
   d=mul(d,B[i][i]);
   const v=div(one,B[i][i]);for(let k=i;k<2*n;k++)B[i][k]=mul(v,B[i][k]);
   for(let j=0;j<n;j++)if(j!==i){const q=B[j][i];for(let k=i;k<2*n;k++)B[j][k]=sub(B[j][k],mul(q,B[i][k]));}
 }
 const C=B.map(r=>r.slice(n)),R=mm(A,C);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(!same(R[i][j],BigInt(i===j)))throw Error("local inverse interval");
 return [C,d];
}
const f0=()=>Array.from({length:6},zero);
function nativeCubic(x,u){
 const axes=[prep(u),prep(fv)], color=sum(3,k=>mul(u[k],fv[k]));
 function W(p,q){return Z.map(i=>Z.map(j=>{
  const [av,h,c]=I(6*p+i),[bv,w,d]=I(6*q+j);
  const rr=add(tv(axes,0,site[av],0,c,bv,w,d),sc(tv(axes,0,site[av],1,c,bv,w,d),eta(av)));
  return p===q?add(rr,cn(i===j?1:0)):rr;
 }));}
 const [IA,dA]=invert(W(0,0)),[IB,dB]=invert(W(1,1)),X=mm(IA,W(0,1)),Y=mm(IB,W(1,0)),tr=trace(mm(Y,X));
 const fac=ldiv(mul(x,b),8*36*(36**3)),vd=mul(mul(dA,dB),fac);
 const rows=k=>Object.fromEntries([11,12,13].map(t=>[t,[0,1].map(()=>kinds.map(zero))]));
 const rows1=rows(),rows3=rows();
 cases.forEach(([lag,r,s,L,R,sgn],i)=>[0,1].forEach(iu=>{
   const v0=R?iu:1-iu,sig=iu===0?1:-1,v=L?iu:1-iu;
   const B=Array.from({length:12},(_,j)=>{const [av,w,c]=I(j);
    const row=h=>sum(2,y=>R?sc(transverse(site[av],[r,y]),h===1-v0?-2:0):sc(inv(site[av],[r,y])[h][v0],iu?-1:1));
    return mul(u[c],add(row(0),sc(row(1),eta(av))));
   });
   const Tt=Array.from({length:12},(_,j)=>{const [bv,w,d]=I(j);
    return sc(sum(2,y=>sum(3,c=>mul(fv[c],tv(axes,L,[s,y],v,c,bv,w,d)))),L?1:sig);
   });
   const nu=neutral[lag];
   const f=mul(color,ldiv(L===R?sc(nu[L?(iu===0?1:2):(iu===0?0:3)],L?4:1):sc(nu[4],2*sig*(L?1:-1)),36**3));
   const av=mv(IA,B.slice(0,6)),eb=mv(IB,B.slice(6)),ya=mv(Y,av),e=eb.map((v,i)=>sub(v,ya[i])),xe=mv(X,e);
   const ell=sub(sub(f,con(Tt.slice(0,6),av)),con(Tt.slice(6),e));
   const cc=sub(sub(con(Tt.slice(0,6),xe),con(Tt.slice(6),mv(Y,xe))),mul(tr,ell));
   rows1[lag][iu][2*L+R]=add(rows1[lag][iu][2*L+R],sc(mul(vd,ell),sgn));
   rows3[lag][iu][2*L+R]=add(rows3[lag][iu][2*L+R],sc(mul(vd,cc),sgn));
 }));
 function fold(rows){
  const ef=(t,u)=>add(...rows[t][u].slice(0,2)),bf=(t,u)=>add(...rows[t][u].slice(2));
  return [...[0,1].map(u=>ldiv(sub(ef(13,u),ef(11,u)),2)),...[0,1].map(u=>ldiv(sub(sub(bf(13,u),ef(13,u)),sub(bf(11,u),ef(11,u))),2)),...rows[12].map(plus)];
 }
 return [fold(rows1),fold(rows3),mul(dA,dB)];
}
const rr=isolatedMarks(),t0=sqrt(lo(3n,5n));let oneSum=f0(),threeSum=f0(),vac=zero();
for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(const t of [-1,0,1]){
 const x=sqrt(rr.rs[i]),src=sqrt(sub(one,rr.rs[i]));b=sqrt(rr.rs[j]);a=sqrt(sub(one,rr.rs[j]));fv=[a,z,z];
 const cos=sc(t0,t),u=[mul(src,cos),mul(src,sqrt(sub(one,mul(cos,cos)))),z],wt=mul(mul(rr.ws[i],rr.ws[j]),t?lo(5n,18n):lo(4n,9n));
 const [q,c,v]=nativeCubic(x,u);
 oneSum=oneSum.map((l,k)=>add(l,mul(wt,q[k])));threeSum=threeSum.map((l,k)=>add(l,mul(wt,c[k])));vac=add(vac,mul(wt,v));
}
if(oneSum.some(q=>q[0]>0n||q[1]<0n))throw Error("independent Mark Haar one-line cancellation");
const P=sc(sub(mul(threeSum[1],threeSum[2]),mul(threeSum[0],threeSum[3])),2);
const D=sc(add(mul(threeSum[4],threeSum[1]),mul(threeSum[5],threeSum[0])),-2);
console.log(JSON.stringify({mass:[String(mnum),String(mden)],scale:String(S),one:oneSum.map(r=>r.map(String)),three:threeSum.map(r=>r.map(String)),vac:vac.map(String),P:P.map(String),D:D.map(String)}));
