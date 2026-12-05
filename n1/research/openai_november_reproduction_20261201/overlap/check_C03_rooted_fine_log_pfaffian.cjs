// Node or V8, exact modular coefficients, no dependencies.
function replay() {
 const p=1009,N=5, ids=Array.from({length:216},(_,i)=>[i%6,Math.floor(i/6)%6,Math.floor(i/36)]).filter(a=>a.reduce((x,y)=>x+y,0)<=N);
 const key=a=>a[0]+6*a[1]+36*a[2], mod=x=>(x%p+p)%p, kmap=new Map(ids.map((a,i)=>[key(a),i])), n=ids.length;
 const inv=x=>{for(let i=1;i<p;i++)if(mod(i*x)===1)return i;throw Error("zero pivot");};
 const degree=ids.map(a=>a.reduce((x,y)=>x+y,0)), pairs=ids.flatMap((a,i)=>ids.flatMap((b,j)=>degree[i]+degree[j]>N?[]:[[i,j,kmap.get(key(a)+key(b))]]));
 const zero=()=>Array(n).fill(0), cn=x=>{let a=zero();a[0]=mod(x);return a;}, add=(a,b)=>a.map((x,i)=>mod(x+b[i])), sc=(a,k)=>a.map(x=>mod(x*k));
 const mul=(a,b)=>{let c=zero();for(const [i,j,k] of pairs)if(a[i]&&b[j])c[k]=mod(c[k]+a[i]*b[j]);return c;};
 const sum=a=>a.reduce(add,zero()), eq=(a,b)=>a.every((x,i)=>x===b[i]);
 const zv=j=>{let a=zero();a[kmap.get(6**j)]=1;return a;};
 const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>sum(r.map((x,i)=>mul(x,B[i][j])))));
 const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
 const one=n=>mat(n,(i,j)=>cn(i===j?1:0));
 const mAdd=(a,b)=>a.map((r,i)=>r.map((v,j)=>add(v,b[i][j])));
 const mSc=(a,k)=>a.map(r=>r.map(v=>sc(v,k)));
 const mEq=(a,b)=>a.every((r,i)=>r.every((v,j)=>eq(v,b[i][j])));
 const tr=a=>sum(a.map((r,i)=>r[i]));
 let vertices=0, resolvent=0, root=0;
 for(let fixture=1;fixture<=8;fixture++){
   const skew=mat(4,(i,j)=>i===j?zero():(i<j?1:-1)===1?cn(j-i===1&&i%2===0?1:0):cn(i-j===1&&j%2===0?-1:0));
   const E=mat(4,(i,j)=>{if(i===j)return zero();const a=Math.min(i,j),b=Math.max(i,j);let zz=add(zv((a+fixture)%3),sc(zv((b+fixture)%3),b+2));return sc(add(sc(zz,fixture),add(mul(zz,zz),mul(mul(zz,zv(0)),zv(1)))),i<j?1:-1);});
   const M=mAdd(skew,E), W=mm(mSc(skew,-1),E);
   const pf=sum([mul(M[0][1],M[2][3]),sc(mul(M[0][2],M[1][3]),-1),mul(M[0][3],M[1][2])]);
   const u=add(pf,cn(-1));let f=zero(),v=cn(1),ref=zero(),w=one(4);
   for(let j=1;j<=N;j++){v=mul(v,u);w=mm(w,W);f=add(f,sc(v,(j%2?1:-1)*inv(j)));ref=add(ref,sc(tr(w),(j%2?1:-1)*inv(2*j)));}
   if(!eq(f,ref))throw Error("Pfaffian log"); vertices+=n;
   const x=[1,2,3,4].map(d=>W.map(r=>r.map(a=>a.map((z,i)=>degree[i]===d?z:0))));
   const [a,b,c,d]=x,a2=mm(a,a),a3=mm(a2,a),a4=mm(a3,a);
   const coeffs=[tr(a),add(tr(b),sc(tr(a2),-inv(2))),sum([tr(c),sc(tr(mm(a,b)),-1),sc(tr(a3),inv(3))]),sum([tr(d),sc(tr(mm(a,c)),-1),sc(tr(mm(b,b)),-inv(2)),tr(mm(a2,b)),sc(tr(a4),-inv(4))])];
   for(const [j,r] of coeffs.entries())for(let i=0;i<n;i++)if(degree[i]===j+1){if(mod(inv(2)*r[i])!==f[i])throw Error("vertex");vertices++;}
   const R=mat(4,(i,j)=>cn(i===j?i+fixture+1:0)),Ri=mat(4,(i,j)=>cn(i===j?inv(i+fixture+1):0));let r=R;
   for(let j=0;j<N;j++)r=mAdd(R,mm(mm(R,E),r));
   if(!mEq(mm(mAdd(Ri,mSc(E,-1)),r),one(4)))throw Error("resolvent chain");resolvent+=16*n;
 }
 // Exact weighted two-factor bound with one fixed marked variable.
 // T[a][b] sums coefficients at weight W(a,b); root-marked mass Tstar counts those containing label 0.
 const deg1=a=>ids.map((b,i)=>b[0]>0?a[i]:0);
 const mass=a=>a.reduce((x,y)=>x+y,0);
 const imul=(a,b)=>{let c=zero();for(const [i,j,k] of pairs)c[k]+=a[i]*b[j];return c;};
 const ij=(a,b)=>a.map(r=>b[0].map((_,j)=>r.map((x,i)=>imul(x,b[i][j])).reduce((a,b)=>a.map((v,i)=>v+b[i]),zero())));
 const stats=A=>{
   const nr=Math.max(...A.map(r=>r.map(mass).reduce((x,y)=>x+y,0)),...A[0].map((_,j)=>A.map(r=>mass(r[j])).reduce((x,y)=>x+y,0)));
   return [nr,A.flat().map(a=>mass(deg1(a))).reduce((x,y)=>x+y,0)];
 };
 for(let f=1;f<80;f++){
   const mk=s=>mat(3,(i,j)=>ids.map((q,k)=>((k+1)*(i+1)*(j+2)*(f+s)+q[(f+s)%3])%11===0?2**Math.abs(i-j):0));
   const a=mk(2),b=mk(5),c=ij(a,b),[l,x]=stats(a),[r,y]=stats(b),[q,z]=stats(c);
   if(q>l*r||z>x*r+l*y)throw Error("root product");
   // Nonnegative coefficients: exact root trace bound under marked-factor cycling.
   const tr0=c.reduce((t,r,i)=>t+mass(deg1(r[i])),0);
   if(tr0>x*r+l*y)throw Error("root trace");root+=3;
 }
 return {vertices,resolvent,root,total:vertices+resolvent+root};
}
if(typeof console!=="undefined") console.log(replay());

