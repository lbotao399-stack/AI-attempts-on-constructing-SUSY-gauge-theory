const P=1009, m=x=>((x%P)+P)%P;
const pow=(x,n)=>{let r=1;for(;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}, inv=x=>pow(x,P-2), I=469,half=inv(2);
const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,i)=>m(s+v*b[i][j]),0)));
const add=(a,b)=>a.map((r,i)=>r.map((v,j)=>m(v+b[i][j]))),sc=(a,c)=>a.map(r=>r.map(v=>m(c*v)));
const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1:0));
const kron=(a,b)=>Array.from({length:a.length*b.length},(_,i)=>Array.from({length:a[0].length*b[0].length},(_,j)=>m(a[Math.floor(i/b.length)][Math.floor(j/b[0].length)]*b[i%b.length][j%b[0].length])));
const a1=[[0,1],[1,0]],a2=[[0,m(-I)],[I,0]],a3=[[1,0],[0,m(-1)]], y=[[0,m(-I)],[I,0]],g=[kron(y,a1),kron(y,a2),kron(y,a3),kron(a1,id(2))];
const H=sc(mm(g[3],g[0]),-I), R=sc(mm(g[1],g[2]),I), ch=mm(sc(add(id(4),H),half),sc(add(id(4),sc(R,-1)),half));
const eta=[[0],[m(-I)],[1]],R1=[[0,0,0],[0,0,-1],[0,1,0]],R2=[[0,0,1],[0,0,0],[-1,0,0]],R3=[[0,-1,0],[1,0,0],[0,0,0]],es=kron(ch,eta);
let tests=0,skips=0;for(const mat of [add(mm(kron(g[1],R2),es),mm(kron(g[2],R3),es)),add(mm(kron(H,id(3)),es),sc(es,-1)),add(mm(kron(id(4),R1),es),sc(es,I))])for(const r of mat)for(const v of r){if(v)throw Error('branch');tests++;}
if(m(ch.reduce((s,r,i)=>m(s+r[i]),0))!==1)throw Error('rank');tests++;
function qm(a,b){return [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]].map(m);}
const qi=a=>[a[0],...a.slice(1).map(x=>m(-x))],C=(a,b)=>qm(qm(qm(a,b),qi(a)),qi(b));
function q(t,i){const d=m(1+t*t);if(!d)return;let a=[m((1-t*t)*inv(d)),0,0,0];a[i]=m(2*t*inv(d));return a;}
for(let j=1;j<101;j++)for(let k=1;k<101;k++){let u=q(j,1),v=q(k,2);if(!u||!v){skips++;continue;}let h=[C(u,v),C(v,qi(u)),C(qi(u),qi(v)),C(qi(v),u)].reduce((a,b)=>a.map((x,i)=>m(x+b[i]))),[c,d,e,f]=h;
if(d||e||f!==m(8*u[0]*u[1]*v[0]*v[2]))throw Error('rooted four leaves');tests+=3;}
console.log(JSON.stringify({tests,skips}));
