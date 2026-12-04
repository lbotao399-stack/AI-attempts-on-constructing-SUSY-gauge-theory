// Standalone Node replay: heavy N36 two-pulse native signed Ward rows.
const N=36,S=10n**48n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=a.flatMap(x=>b.map(y=>x*y));return iv(fd(min(c),S),cd(max(c),S))};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<45;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=45;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);
const tset=[-11,0,11],xset=[-1,0,1];
let kern=Object.fromEntries(tset.flatMap(t=>xset.map(x=>[[t,x],Array.from({length:3},zero)])));
let neutral=Array.from({length:4},zero);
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
   k[2]=add(k[2],sc(f,x*wt));
  }
  if(t===11){const np=sc(add(cn(1),c1),2), mr=mul(np,st);
   for(const [i,v] of [mul(sub(a,b),np),mul(add(a,b),mr),mul(sub(a,b),mr),mul(add(a,b),np)].entries())neutral[i]=add(neutral[i],sc(v,wt));
  }
 }
}
const C=(r,i=zero())=>[r,i], cm=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])), add(mul(a[0],b[1]),mul(a[1],b[0]))], ca=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])], cj=a=>[a[0],neg(a[1])], cnorm=a=>add(mul(a[0],a[0]),mul(a[1],a[1])), cnneg=a=>a.map(neg), csu=(a,b)=>ca(a,cnneg(b));
const cv=(a,b)=>cm(a,cj(b)).map(x=>div(x,cnorm(b)));
const site=[[0,0],[0,1],[11,0],[11,1]];
const inv=(a,b)=>{const [t,x]=site[a],[s,y]=site[b];const [gp,gm,g1]=kern[[t-s,x-y]].map(e=>ldiv(e,36**3));return [[gp,g1],[g1,gm]]};
const update=C(lo(-3200n,160801n),lo(31920n,160801n));
const updateConj=cj(update);
const mat=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>{
 const a=i>>1,b=j>>1,u=i%2,v=j%2,d=inv(a,b^1); 
 // For target b odd (input from site x=1), the other site is x=0 and its forward hop has P_-.
 const spin=(u0,v0)=>u0===v0?1:b%2?-1:1;
 const k=neg(ldiv(add(sc(d[u][0],spin(0,v)),sc(d[u][1],spin(1,v))),2));
 return ca(C(cn(i===j?1:0)),cm(C(k),b%2?update:updateConj));
}));
function determinant(mat){
let det=C(cn(1));
const nn=mat.length;
for(let i=0;i<nn;i++){
 const pivot=mat[i][i]; if(!(pivot[0][0]>S/2n)) throw Error("pivot guard");
 det=cm(det,pivot);
 for(let k=i+1;k<nn;k++){const f=cv(mat[k][i],pivot);for(let j=i+1;j<nn;j++)mat[k][j]=csu(mat[k][j],cm(f,mat[i][j]));}
}
return det;
}
const det8=determinant(mat);
const mat4=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>{
 const d=inv(i,j^1), si=i%2?-1:1,sj=j%2?-1:1;
 const r=neg(ldiv(add(add(d[0][0],sc(d[0][1],sj)),sc(add(d[1][0],sc(d[1][1],sj)),si)),2));
 return ca(C(cn(i===j?1:0)),cm(C(r),j%2?update:updateConj));
}));
const det4=determinant(mat4), overlaps=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
if(!det8.every((a,i)=>overlaps(a,det4[i])))throw Error("Sylvester complement disagrees");
const pf=cnorm(det8),sin2=lo(1600n,160801n);
const U=Array.from({length:36},(_,t)=>t===0||t===11?1:0), W=t=>U[(t+36)%36];
const e=U.map((_,t)=>W(t+1)-W(t-1));
const dotlag=(a,b)=>a.reduce((sum,x,t)=>sum+x*b[(t+11)%36],0);
if(dotlag(U,U)!==1||dotlag(e,e)!==2||dotlag(U,e)!==0||dotlag(e,U)!==0)throw Error("origin correlations");
if(4*U.reduce((s,v)=>s+v,0)+U.filter((u,t)=>u!==W(t+1)).length!==12)throw Error("action multiplicity");
const N3=36**3;
const colorAndClock=ldiv(sin2,36*N3);
const rows=neutral.map((x,i)=>ldiv(mul(x,colorAndClock),N3*(i===0||i===3?4:2)));
const rawRows=rows.map(v=>mul(v,pf));
if(pf[0]<=995124139934895881961202877006477282879054543700n||pf[1]>=995124139934895881961202877006477282879054544200n)throw Error("oriented sea fixture");
const expected=[-21027774045630084253518109630454953n,9578553286329270338567533123235950n,-15085367869661716877869361831651738n,7758463702599902157038983949899146n];
if(rawRows.some(([l,h],i)=>l<expected[i]-15n||h>expected[i]+15n||l>h))throw Error("native row fixture");
function show(a){return a.map(x=>x.toString())}
function small(a){return a.map(x=>Number(x)/1e48)}
console.log(JSON.stringify({pf:show(pf),rows:rows.map(show),rawRows:rawRows.map(show),display:{pf:small(pf),rows:rows.map(small),rawRows:rawRows.map(small)}}));
