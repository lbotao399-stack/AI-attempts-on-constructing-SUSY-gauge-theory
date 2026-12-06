const p=1009,m=x=>((x%p)+p)%p;
function inv(x){let r=1,k=p-2;x=m(x);if(!x)throw Error('division');while(k){if(k&1)r=m(r*x);k>>=1;x=m(x*x);}return r}
const n=8,ids=Array.from({length:n},(_,i)=>i);
const chir=[1,-1,1,-1], plus=5, minus=10;
const pop=x=>[0,1,2,3].filter(j=>x&(1<<j)).length;
const z=()=>ids.map(()=>ids.map(()=>0));
const C=D=>ids.map(i=>ids.map(j=>i%2?m(-D[i-1][j]):D[i+1][j]));
const pf=(A,L=ids)=>L.length?m(L.slice(1).reduce((v,j,k)=>v+(-1)**k*A[L[0]][j]*pf(A,L.slice(1).filter(u=>u!==j)),0)):1;
const mode=(D,j,t)=>{
 if(t<=0){for(let a=0;a<4;a++)D[j+a][j+a]=+(t===-1?a>=2:t===-2?a<2:t===-3);return;}
 const a=m(t*t*inv(1+t*t)),b=m(t*inv(1+t*t));
 for(let k=0;k<4;k++)D[j+k][j+k]=a;
 for(let k=0;k<2;k++){D[j+k][j+2+k]=m((-1)**k*b);D[j+2+k][j+k]=m(-((-1)**k)*b);}
};
const count=types=>types.reduce((a,t)=>[a[0]+2*+(t===0||t===-1),a[1]+2*+(t===0||t===-2)],[0,0]);
let checks=0,allowed=0,forbidden=0;
function assert(x){if(!x)throw Error(checks);checks++;}
for(let t=-3;t<=12;t++)for(let s=-3;s<=12;s++){
 const D=z();mode(D,0,t);mode(D,4,s);
 const scalar=u=>{
  const A=D.map((r,i)=>r.map((x,j)=>m(x+(i===j?u[i>>1]*inv(1-u[i>>1]):0))));
  return m(pf(C(A))*u.reduce((x,y)=>m(x*(1-y)),1));
 };
 const F=Array.from({length:16},(_,b)=>scalar([0,1,2,3].map(i=>b&(1<<i)?inv(2):0)));
 const c=F.map((v,S)=>m(F.reduce((x,y,T)=>x+((S&T)===T?(-1)**pop(S^T)*y:0),0)*2**pop(S)));
 const h=count([t,s]); 
 for(let S=0;S<16;S++){
  const L=[pop(S&plus),pop(S&minus)];
  const bad=2*L[0]<h[0]||2*L[1]<h[1]||2*(L[0]-L[1])!==h[0]-h[1];
  assert(!bad||c[S]===0);if(bad)forbidden++;if(!bad&&c[S])allowed++;
 }
 for(let seed=1;seed<=7;seed++){
  const u=[0,1,2,3].map(j=>m((j+1)*(seed+2)*inv(37+seed)));
  if(u.includes(1))continue;
  const q=[0,1,2,3].map(j=>m((j+2)*inv(17+seed))), scaled=u.map((v,j)=>m(v*q[j]));
  if(scaled.includes(1))continue;
  const evalP=U=>m(c.reduce((sum,a,S)=>sum+m(a*[0,1,2,3].reduce((x,j)=>m(x*((S&(1<<j))?U[j]:1)),1)),0));
  assert(evalP(u)===scalar(u));assert(evalP(scaled)===scalar(scaled));
  let av=0;
  for(let S=0;S<16;S++){
   const w=q.reduce((x,v,j)=>m(x*(S&(1<<j)?v:1-v)),1);
   av=m(av+w*scalar(u.map((v,j)=>S&(1<<j)?v:0)));
  }
  assert(av===evalP(scaled));
 }
}
console.log({checks,allowed,forbidden});
