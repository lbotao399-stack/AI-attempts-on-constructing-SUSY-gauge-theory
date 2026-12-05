const p=1009,m=x=>((x%p)+p)%p;
const pw=(a,n)=>{let r=1;for(;n;n>>=1,a=m(a*a))if(n&1)r=m(r*a);return r;};const inv=a=>pw(a,p-2);
const I=469, mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,i)=>m(s+v*b[i][j]),0)));
const add=(a,b)=>a.map((r,i)=>r.map((v,j)=>m(v+b[i][j]))),sc=(a,c)=>a.map(r=>r.map(v=>m(c*v)));
const kr=(a,b)=>Array.from({length:a.length*b.length},(_,i)=>Array.from({length:a[0].length*b[0].length},(_,j)=>m(a[Math.floor(i/b.length)][Math.floor(j/b[0].length)]*b[i%b.length][j%b[0].length])));
const sx=[[0,1],[1,0]],sy=[[0,m(-I)],[I,0]],sz=[[1,0],[0,m(-1)]],id=[[1,0],[0,1]];
const G=[kr(sy,sx),kr(sy,sy),kr(sy,sz),kr(sx,id)];
const Z=G.map(x=>sc(x,0))[0],d=v=>v.reduce((a,x,i)=>add(a,sc(G[i],x)),Z);let tests=0;
for(let j=1;j<=14000;j++){
const x=Array.from({length:4},(_,k)=>m((1+k)*j*j+937*(k+3)*j+101*k*k)),q=m(j*j+31*j+2),y=[...x.slice(0,3),m(x[3]+q)];
const T=mm(mm(d(x),G[0]),mm(d(y),G[0]));const v=m(T.reduce((s,r,i)=>s+r[i],0));
if(v!==m(4*(2*x[0]*x[0]-x.reduce((s,t,k)=>s+t*y[k],0))))throw Error("trace");
tests++;}
const EN=m(2*inv(4)-1), EX=m(inv(4)), ENX=m(2*inv(24)-inv(4));
if(m(4*(-EN+2*EX+4*ENX))!==m(4*inv(3)))throw Error("spherical moment");
tests++;console.log(JSON.stringify({tests}));
