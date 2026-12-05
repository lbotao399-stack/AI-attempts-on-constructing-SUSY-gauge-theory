// Exact finite exterior algebra of the genuine self-conjugate GW class (modular replay).
const assert=require('node:assert/strict'),p=1009,n=8,L=1<<n;
const f=x=>(x%p+p)%p;
const pow=(a,n)=>{let b=1;while(n){if(n&1)b=f(a*b);a=f(a*a);n>>=1;}return b;};
const inv=a=>pow(f(a),p-2), pars=[...Array(L)].map((_,i)=>i.toString(2).replaceAll("0","").length);
function pg(k=0){const a=new Int32Array(L);a[0]=k;return a;}
const plus=(a,b,c=1)=>a.map((v,i)=>f(v+c*b[i]));
const scale=(a,x)=>a.map(v=>f(v*x));
function mul(a,b){const c=pg();for(let i=0;i<L;i++)if(a[i])for(let j=0;j<L;j++)if(b[j]&&!(i&j)){
 let k=0;for(let v=0;v<n;v++)if(i&(1<<v))k+=pars[j&((1<<v)-1)]; const h=i|j;
 c[h]=f(c[h]+(k&1?-1:1)*a[i]*b[j]);}return c;}
const e=i=>{const a=pg();a[1<<i]=1;return a;};
function der(a,i){const m=1<<i;let b=pg();for(let j=m;j<L;j++)if(j&m)b[j^m]=f((pars[j&(m-1)]&1?-1:1)*a[j]);return b;}
function series(a,kind){let b=pg(kind==='log'?0:1),v=pg(1),fat=1;
 for(let i=1;i<=n/2;i++){v=mul(v,a);fat=f(fat*i);const x=kind==='log'?inv(i)*(i&1?1:-1):kind==='exp'?inv(fat):i&1?-1:1;b=plus(b,v,x);}return b;}
const ms=(x,y,k=1)=>x.map((r,i)=>r.map((v,j)=>f(v+k*y[i][j])));
const mt=x=>x.map((r,i)=>r.map((_,j)=>x[j][i]));
const mm=(x,y)=>x.map(r=>y[0].map((_,j)=>f(r.reduce((s,v,k)=>s+v*y[k][j],0))));
const sc=(x,s)=>x.map(r=>r.map(v=>f(s*v)));
const eye=k=>Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>+(i===j)));
const mat=(k,fn)=>Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>f(fn(i,j))));
const ten=(x,y)=>mat(x.length*y.length,(i,j)=>x[Math.floor(i/y.length)][Math.floor(j/y.length)]*y[i%y.length][j%y.length]);
const I=eye(n),gamma=mat(n,(i,j)=>+(i===j)*(i<4?1:-1)),J=ten(eye(4),[[0,1],[-1,0]]),C=mm(J,gamma);
let tests=0,neg=0;
function check(a,b){assert.deepEqual(a,b);tests+=a.length;}
const vFrom=G=>G.map(r=>r.reduce((v,k,i)=>plus(v,e(i),k),pg()));
const dv=vec=>vec.reduce((s,v,i)=>plus(s,der(v,i)),pg());
const tr=G=>f(G.reduce((s,r,i)=>s+r[i],0));
for(let N=1;N<=56;N++){
 let W=pg(0),idx=pg(0),dm=pg(0),avgV=Array.from({length:n},()=>pg()),Vrho=Array.from({length:n},()=>pg()),Vcov=Array.from({length:n},()=>pg());
 for(let v=0;v<3;v++){
  let R=eye(4);
  for(let b=0;b<5;b++){
   let x=b%4,y=(b+1)%4;const k=(N+3*v+2*b+1)%21,c=f((1-k*k)*inv(1+k*k)),s=f(2*k*inv(1+k*k));
   let M=eye(4);M[x][x]=M[y][y]=c;M[x][y]=s;M[y][x]=f(-s);R=mm(R,M);
  }
  const Q=mat(4,(i,j)=>+(i===j)*((i+v+N)%3?1:-1));
  const S=ten(mm(mm(R,Q),mt(R)),eye(2));
  const D=sc(ms(I,mm(gamma,S)),f(3*inv(4))),A=mm(C,D),G=mm(gamma,ms(I,D,-2*inv(3)));
  assert(A.every((r,i)=>r.every((v,j)=>f(v+A[j][i])===0)));tests++;
  assert(ms(mm(mt(G),A),mm(A,G)).flat().every(x=>!x));tests++;
  let q=pg();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)q[(1<<i)|(1<<j)]=A[i][j];
  const E=series(q,'exp'),V=vFrom(G),w=inv(3);
  W=plus(W,E,w);idx=plus(idx,E,w*tr(G));dm=plus(dm,q,w);
  for(let i=0;i<n;i++){
   avgV[i]=plus(avgV[i],V[i],w);
   Vrho[i]=plus(Vrho[i],mul(E,V[i]),w);
   Vcov[i]=plus(Vcov[i],mul(q,V[i]),w);
  }
 }
 check(dv(Vrho),idx);
 const h=plus(W,pg(1),-1),Wm=series(h,'inverse'),action=series(h,'log'),Vbar=Vrho.map(v=>mul(Wm,v));
 const actionVariation=Vbar.reduce((s,v,i)=>plus(s,mul(v,der(action,i))),pg());
 check(plus(dv(Vbar),actionVariation,-1),mul(idx,Wm));
 for(let i=0;i<n;i++){
  const expected=plus(Vcov[i],mul(dm,avgV[i]),-1);
  for(let j=0;j<L;j++)if(pars[j]===3){assert.equal(Vbar[i][j],expected[j]);tests++;}
 }
 const wrong=dv(avgV.map(x=>mul(W,x)));
 if(wrong.some((v,k)=>v!==idx[k]))neg++;
}
assert(neg===56);
console.log({tests,meanOnlyFailures:neg});
