const N=16,B=10n**18n,ck=(p,m)=>{if(!p)throw Error(m)};
const fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ce=(x,y)=>-fl(-x,y);
const box=x=>[BigInt(x)*B,BigInt(x)*B],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];let x=v.reduce((s,t)=>s<t?s:t),y=v.reduce((s,t)=>s>t?s:t);return [fl(x,B),ce(y,B)]};
const sq=a=>{let l=a[0],h=a[1],v=l*l,w=h*h;return [l<=0n&&h>=0n?0n:fl(v<w?v:w,B),ce(v>w?v:w,B)]};
const di=(a,k)=>[fl(a[0],BigInt(k)),ce(a[1],BigInt(k))];
const inv=a=>{ck(a[0]>0n,"denominator");return [fl(B*B,a[1]),ce(B*B,a[0])]};
function isqrt(n){ck(n>=0n,"sqrt");if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
const root=a=>{let x=isqrt(B*a[0]),y=isqrt(B*a[1]);return [x,y*y===B*a[1]?y:y+1n]};
let c=box(0);for(let j=0;j<3;j++)c=root(di(add(box(1),c),2));
let s=root(sub(box(1),sq(c))),cs=[box(1)],ss=[box(0)];
for(let j=1;j<2*N;j++){let x=cs[j-1],y=ss[j-1];cs.push(sub(mul(x,c),mul(y,s)));ss.push(add(mul(x,s),mul(y,c)));}
const ci=i=>cs[(2*i+1)%(2*N)],si=i=>ss[(2*i+1)%(2*N)];
let A=Array(N*N),B1=A.slice(),B2=A.slice();
for(let i=0;i<N;i++)for(let j=0;j<N;j++){
 let a=box(0),b=box(0),Wi=sub(sub(box(4),ci(i)),ci(j)),Sij=add(sq(si(i)),sq(si(j)));
 for(let k=0;k<N;k++)for(let l=0;l<N;l++){
  let w=sub(sub(Wi,ci(k)),ci(l)),d=add(add(add(sq(w),Sij),sq(si(k))),sq(si(l))),iv=inv(d);
  a=add(a,mul(w,iv));b=add(b,iv);
 }
 A[i*N+j]=di(a,N*N);let q=di(b,N*N);B1[i*N+j]=mul(si(i),q);B2[i*N+j]=mul(si(j),q);
}
let cache=new Map(),m0=x=>(x%(2*N)+2*N)%(2*N);
function cov(x,y){let key=x+","+y;if(cache.has(key))return cache.get(key);let a=box(0),b=box(0),d=box(0);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
  let k=i*N+j,p=m0((2*i+1)*x+(2*j+1)*y);
  a=add(a,mul(A[k],cs[p]));b=add(b,mul(B1[k],ss[p]));d=add(d,mul(B2[k],ss[p]));
 }
 a=di(a,N*N);b=di(b,N*N);d=di(d,N*N);
 let z=mul(box(2),sub(add(sq(b),sq(d)),sq(a)));cache.set(key,z);return z;
}
const P=[[1,0],[2,0],[2,1],[3,0],[3,1],[3,2],[4,0]],w=[-24,419,-32,-1574,221,-10,1000];
let Q=box(0);
for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)Q=add(Q,mul(box(w[i]*w[j]),cov(P[i][1]-P[j][0],P[i][0]-P[j][1])));
ck(Q[1]<-B/1000n,"periodic strict-half negative");
console.log(JSON.stringify({N,interval:Q.map(String),scale:String(B),distinct:cache.size}));
