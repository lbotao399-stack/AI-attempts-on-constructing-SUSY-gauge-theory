let seed=923;function rand(){seed=(seed*1664525+1013904223)>>>0;return seed/4294967296}
const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(a,s)=>a.map(x=>x*s),norm=a=>Math.hypot(...a),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),conj=q=>[q[0],-q[1],-q[2],-q[3]],mul=(q,p)=>[q[0]*p[0]-q[1]*p[1]-q[2]*p[2]-q[3]*p[3],q[0]*p[1]+q[1]*p[0]+q[2]*p[3]-q[3]*p[2],q[0]*p[2]-q[1]*p[3]+q[2]*p[0]+q[3]*p[1],q[0]*p[3]+q[1]*p[2]-q[2]*p[1]+q[3]*p[0]],one=[1,0,0,0],pow=(q,n)=>{let a=one;for(let i=0;i<n;i++)a=mul(a,q);return a},E=a=>{let r=norm(a),s=r?Math.sin(r)/r:1;return [Math.cos(r),...a.map(x=>s*x)]},comm=(q,p)=>norm(sub(mul(q,p),mul(p,q))),curv=q=>q.slice(1),qr=q=>norm(sub(q,one)),randomQ=()=>{let a=Array.from({length:4},()=>2*rand()-1);return scale(a,1/norm(a))},root=(q,N)=>{let z=q[0]<0?-1:1,p=scale(q,z),v=p.slice(1),l=norm(v),t=Math.atan2(l,p[0]);return [z,[Math.cos(t/N),...v.map(x=>x*(l?Math.sin(t/N)/l:1/N))]]};
let count=0,maxRoot=0,maxRatio=0,maxChord=0;
for(const N of [1,2,3,5,17,64,200]){
for(let j=0;j<150;j++){
const p=randomQ(),q=randomQ(),[zp,r]=root(p,N),[zq,s]=root(q,N);
maxRoot=Math.max(maxRoot,norm(sub(scale(pow(r,N),zp),p)),norm(sub(scale(pow(s,N),zq),q)));
let c=comm(p,q),d=comm(r,s);if(c>1e-12)maxRatio=Math.max(maxRatio,d*N*N/c);
if(d> Math.PI*Math.PI/(4*N*N)*c+1e-13)throw Error("root comm");
const pla=mul(mul(mul(r,s),conj(r)),conj(s)),ch=qr(pla);
maxChord=Math.max(maxChord,Math.abs(ch-d),Math.abs(ch*ch-norm(curv(pla))**2-ch**4/4));count++;
}}
let maxTree=0,maxGen=0,maxPath=0,maxDiff=0;
for(let n of [2,3,4]){
const sites=Array.from({length:n**4},(_,z)=>Array.from({length:4},(_,i)=>Math.floor(z/n**i)%n)),idx=x=>x.reduce((z,v,i)=>z+v*n**i,0),step=(x,i)=>x.map((z,j)=>j===i?(z+1)%n:z),isTree=(x,i)=>x[i]+1<n && x.slice(0,i).every(v=>v===0),isGen=(x,i)=>x[i]+1===n && x.every((v,j)=>i===j||v===0),path=x=>[3,2,1,0].flatMap(i=>Array(x[i]).fill(i)),gauge=(U,g)=>(x,i)=>mul(mul(g[idx(x)],U(x,i)),conj(g[idx(step(x,i))])),trav=(U,p)=>{let x=[0,0,0,0],q=one;for(let i of p){q=mul(q,U(x,i));x=step(x,i)}return q;};
for(let trial=0;trial<18;trial++){
const H=Array.from({length:4},()=>randomQ()), roots=H.map(q=>root(q,n)),V=(x,i)=>scale(roots[i][1],x[i]===n-1?roots[i][0]:1);
const g=sites.map(x=>trav(V,path(x))),B=gauge(V,g);
for(let x of sites)for(let i=0;i<4;i++){if(isTree(x,i))maxTree=Math.max(maxTree,norm(sub(B(x,i),one)));if(isGen(x,i))maxGen=Math.max(maxGen,norm(sub(B(x,i),H[i])));count++}
const aa=sites.map(x=>Array.from({length:4},(_,i)=>isTree(x,i)||isGen(x,i)?[0,0,0]:Array.from({length:3},()=>.02*(rand()-.5))));
let eps=1e-5;const A=(x,i)=>mul(B(x,i),E(scale(aa[idx(x)][i],eps)));
for(let x of sites)for(let i=0;i<4;i++){
let D=[...path(x),i],Z=[...(x[i]===n-1?Array(n).fill(i):[]),...path(step(x,i))];if(D.length!==Z.length)throw Error("length");
let pw=trav(A,D),zw=trav(A,Z),pb=trav(B,D),zb=trav(B,Z);maxPath=Math.max(maxPath,norm(sub(sub(pw,zw),sub(A(x,i),x[i]===n-1?H[i]:one))));
let rate=scale(sub(sub(pw,zw),sub(pb,zb)),1/eps);let exact=mul(B(x,i),[0,...aa[idx(x)][i]]);maxDiff=Math.max(maxDiff,norm(sub(rate,exact)));count++;
}
}}
let out={count,maxRoot,maxRatio,maxChord,maxTree,maxGen,maxPath,maxDiff};if(maxRoot>1e-11||maxRatio>Math.PI*Math.PI/4+1e-11||maxChord>1e-11||maxTree>1e-11||maxGen>1e-11||maxPath>1e-11||maxDiff>1e-8)throw Error(JSON.stringify(out));console.log(out);