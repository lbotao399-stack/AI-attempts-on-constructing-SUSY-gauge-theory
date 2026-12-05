function q(n,d=1n){let a=n<0n?-n:n,b=d;while(b){let t=a%b;a=b;b=t;}return [n/a,d/a];}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const v=q(1n,4n), pow=(a,n)=>Array.from({length:n}).reduce(x=>mul(x,a),q(1n));
const g=(k)=>k%2?q(0n):mul(q(Array.from({length:k/2},(_,i)=>BigInt(2*i+1)).reduce((a,b)=>a*b,1n)),pow(v,k/2));
const mon=(c,k)=>[q(BigInt(c)),k];
const plus=(a,b)=>a.concat(b), times=(a,b)=>a.flatMap(([c,k])=>b.map(([d,l])=>[mul(c,d),k.map((x,i)=>x+l[i])])); 
const E=a=>a.reduce((s,[c,k])=>add(s,k.reduce((t,i)=>mul(t,g(i)),c)),q(0n));
const cov=(a,b)=>add(E(times(a,b)),neg(mul(E(a),E(b))));
const u=Array.from({length:6},(_,i)=>[mon(1,Array.from({length:6},(_,j)=>i===j?1:0))]);
const x=u.slice(0,3),y=u.slice(3), r=x.flatMap(a=>times(a,a)),s=y.flatMap(a=>times(a,a)), cross=[0,1,2].map(i=>plus(times(x[(i+1)%3],y[(i+2)%3]),times(x[(i+2)%3],y[(i+1)%3]).map(([c,k])=>[neg(c),k])));
const Q=cross.flatMap(a=>times(a,a)), scale=(a,c)=>a.map(([d,k])=>[mul(d,c),k]);
const W=plus(scale(plus(times(r,r),times(s,s)),q(2n,3n)),scale(Q,q(-2n))), H=scale(plus(r,s),q(-1n,3n));
for(const [a,b] of [[E(Q),q(3n,8n)],[E(times(Q,Q)),q(15n,32n)],[cov(Q,W),q(-1n,32n)],[cov(Q,H),q(-1n,8n)]])if(a[0]!==b[0]||a[1]!==b[1])throw Error("exact Wick coefficient mismatch");
console.log("exact E q=3/8, E q²=15/32, cov(q,W)=-1/32 and cov(q,H)=-1/8");