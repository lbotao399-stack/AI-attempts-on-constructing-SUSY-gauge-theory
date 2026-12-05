// Exact combined rotation and overlapping Grassmann-polynomial checks.
const P=1009,m=x=>((x%P)+P)%P;
function inv(x){let a=m(x),s=1;if(!a)throw Error("zero denominator");for(let k=P-2;k;k>>=1,a=m(a*a))if(k&1)s=m(s*a);return s;}
const ids=n=>Array.from({length:n},(_,i)=>i),sum=x=>m(x.reduce((u,v)=>u+v,0)),ci=ids(3),delta=(i,j)=>+(i===j);
function rot(v,b){const n=sum(v.map(x=>x*x));return ci.map(i=>ci.map(j=>{const k=3-i-j;return m(2*(v[i]*v[j]-n*delta(i,j))+(i===j?0:2*b*v[k]*(i===(k+2)%3?1:-1)));}));}
const g=[];
for(const i of ci)for(const j of ci)if(i!==j){const k=3-i-j,e=j===(i+1)%3?1:-1;
 for(const a of [-1,1])for(const b of [-1,1])g.push({idx:[i,j,k],sig:[a,b,a*b*e]});}
if(g.length!==24)throw Error("rotation group");
const acts=(s,v)=>s.idx.map((j,i)=>m(v[j]*s.sig[i]));
function qu(v){const a=sum(v.map(z=>z*z)),d=inv(1+a);return [m((1-a)*d),v.map(x=>m(2*x*d))];}
let checks=0;function ck(x,y,msg){if(m(x-y))throw Error(msg);checks++;}
for(let h=1;h<=84;h++){
 const [b,v]=qu([h,h%7,3*h%11]),a=m(-4*inv(3)*sum(v.map(x=>x*x)));
 for(const i of ci)for(const j of ci)
 ck(sum(g.map(s=>rot(acts(s,v),b)[i][j]))*inv(g.length),a*delta(i,j),"isotropic adjoint mean");
}
const n=12,flip=(u,v)=>{let e=0;for(let j=0;j<n;j++)if(u>>j&1)for(let k=0;k<j;k++)if(v>>k&1)e^=1;return e?-1:1;};
const U=new Map([[0,1]]);
function inc(x,k,r){r=m((x.get(k)||0)+r);if(r)x.set(k,r);else x.delete(k);return x;}
const add=(x,y,k=1)=>{for(const [j,v] of y)inc(x,j,v*k);return x;};
function mul(X,Y){const r=new Map();for(const[u,a]of X)for(const[v,b]of Y)if(!(u&v))inc(r,u|v,flip(u,v)*a*b);return r;}
function exp(A){const r=new Map(U);let v=U;for(let j=1;j<=n/2;j++){const z=mul(v,A);v=add(new Map(),z,inv(j));add(r,v);}return r;}
function create(G,links){const t=new Map();for(const [l,r,b,v] of links){const Q=rot(acts(G,v),b);for(let i=0;i<3;i++)for(let j=0;j<3;j++){const a=l+i,c=r+j;inc(t,(1<<a)|(1<<c),Q[i][j]);}}return exp(t);}
const [b,v]=qu([2,3,1]),[c,w]=qu([1,0,3]),[e,x]=qu([2,2,3]);
const A=g.map(k=>create(k,[[0,3,b,v],[3,6,c,w]])),B=g.map(k=>create(k,[[6,9,e,x]]));
const av=X=>X.reduce((o,q)=>add(o,q,inv(X.length)),new Map());
const lhs=av(A.flatMap(a=>B.map(b=>mul(a,b)))),rhs=mul(av(A),av(B));
for(let i=0;i<1<<n;i++)ck(lhs.get(i)||0,rhs.get(i)||0,"conditional average before fermionic trace");
console.log({checks,rotationOrder:g.length,independentClusterPairs:g.length**2,prime:P});
