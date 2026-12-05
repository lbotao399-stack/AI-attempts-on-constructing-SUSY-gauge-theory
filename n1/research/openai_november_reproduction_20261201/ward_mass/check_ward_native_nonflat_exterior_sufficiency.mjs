// Exact spectral/radial cubature and bordered fifth-link Schur checks.
const p=1009,u=x=>((x%p)+p)%p;
const inv=x=>{let z=1,t=u(x);if(!t)throw Error("singular");for(let n=p-2;n;n>>=1,t=u(t*t))if(n&1)z=u(z*t);return z;};
const arr=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>u(f(i,j))));
const Id=n=>arr(n,n,(i,j)=>i===j?1:0);
const A=(m,n)=>arr(m.length,m[0].length,(i,j)=>m[i][j]+n[i][j]);
const N=m=>arr(m.length,m[0].length,(i,j)=>-m[i][j]);
const D=(m,n)=>A(m,N(n));
const M=(m,n)=>arr(m.length,n[0].length,(i,j)=>m[i].reduce((q,x,k)=>u(q+x*n[k][j]),0));
const join=(m,n)=>m.map((row,i)=>[...row,...n[i]]);
function solve(H,B=Id(H.length)){
 const n=H.length, e=join(H,B);let det=1;
 for(let i=0;i<n;i++){
   let j=i;while(j<n&&!e[j][i])j++;if(j===n)return{det:0};
   if(i!==j){[e[i],e[j]]=[e[j],e[i]];det=u(-det);}
   const v=e[i][i],w=inv(v);det=u(det*v);
   for(let k=i;k<e[i].length;k++)e[i][k]=u(e[i][k]*w);
   for(let r=0;r<n;r++)if(r!==i){let v=e[r][i];for(let k=i;k<e[r].length;k++)e[r][k]=u(e[r][k]-v*e[i][k]);}
 }
 return {det,x:e.map(row=>row.slice(n))};
}
let checks=0,seed=45,forced=0;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%19-9;};
const ck=(a,b)=>{if(a!==b)throw Error("exact mismatch");checks++;};
for(let t=0;t<136;t++){
 const n=4+t%5,m=6,Aa=arr(n,n,(i,j)=>j<i?0:j===i?1+rnd()*rnd()%97||1:rnd());
 if(!solve(Aa).det)continue;
 const C=arr(n,m,rnd),E=arr(m,m,rnd),L=arr(m,n,rnd),G=arr(m,m,rnd);
 const ra=arr(n,1,rnd),ta=arr(1,n,rnd),tv=arr(1,m,rnd),re=arr(m,1,rnd), fn=arr(1,1,rnd);
 if(t%22===0){for(let i=0;i<n;i++)C[i].fill(0);for(let i=0;i<m;i++){E[i].fill(0);G[i]=Id(m)[i];}E[0][0]=p-1;forced++;}
 const aa=solve(Aa,join(C,ra));
 const ac=aa.x.map(x=>x.slice(0,m)),ar=aa.x.map(x=>x.slice(m));
 const X=D(E,M(L,ac)),y=D(re,M(L,ar)),H=D(tv,M(ta,ac)),gamma=D(fn,M(ta,ar));
 const S=A(Id(m),M(X,G)),rho=M(H,G);
 const full=[...join(join(Aa,M(C,G)),ra),...join(join(L,A(Id(m),M(E,G))),re),...join(join(ta,M(tv,G)),fn)];
 const computed=u(aa.det*solve([...join(S,y),...join(rho,gamma)]).det);
 ck(computed,solve(full).det);
 ck(u(aa.det*solve(S).det),solve([...join(Aa,M(C,G)),...join(L,A(Id(m),M(E,G)))]).det);
 if(t%22===0)ck(solve(S).det,0);
}
// Sphere monomials for the rational weighted octahedron/cube rule. Odd signs
// cancel. Work exactly with squared coordinates; no sqrt(1/3) in this check.
function pow(a,n){let r=1;for(let i=0;i<n;i++)r=u(r*a);return r;}
function df(n){let r=1;for(let k=n;k>0;k-=2)r=u(r*k);return r;}
for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)for(let c=0;c<=4-a-b;c++){
 const e=[a,b,c],n=a+b+c;
 let cube=0,axis=0,haar=0;
 if(e.every(v=>!(v%2))){
    cube=pow(inv(3),n/2);
    axis=e.reduce((z,x,i)=>z+(e.every((q,j)=>j===i||!q)?1:0),0)*inv(3);
    haar=u(e.reduce((z,q)=>u(z*df(q-1)),1)*inv(df(n+1)));
 }
 ck(u(2*inv(5)*axis+3*inv(5)*cube),haar);
}
// Higher radial moments and full exterior TV are irrelevant to degree two.
for(let j=0;j<128;j++){
 const c=[rnd(),rnd(),rnd()],P=[-1,3,-3,1],data=[0,1,2,3].map(x=>u(c[0]+c[1]*x+c[2]*x*x));
 ck(u(data.reduce((s,x,i)=>s+x*P[i],0)),0);
}
console.log({checks,singularSchurControls:forced,prime:p});
