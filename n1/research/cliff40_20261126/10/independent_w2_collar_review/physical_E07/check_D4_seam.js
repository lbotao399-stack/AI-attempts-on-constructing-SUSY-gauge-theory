const N=4,V=N**4;
let seed=172;function rnd(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed>>>10}
const z=()=>rnd()%13-6,A=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function mv(x,i,d,ap){let n=N**i,a=Math.floor(x/n)%N,b=(a+d+N)%N;return [x+(b-a)*n,ap&&i===0&&Math.abs(a-b)>1?-1:1]}
const F=A(V,()=>A(6,()=>A(3,z))),l=A(V,()=>A(3,()=>A(4,z))),xi=A(V,()=>A(4,z)),G=A(4,()=>A(6,()=>A(4,()=>A(4,z))));
const Q=A(4,()=>A(V,()=>{let k=rnd()%3,s=rnd()%2?1:-1,t=rnd()%2?1:-1;return [[k,s],[(k+1)%3,t],[(k+2)%3,s*t]]}));
function rot(v,r,iv){let a=[0,0,0];r.forEach(([j,s],i)=>{if(iv)a[j]=s*v[i];else a[i]=s*v[j]});return a}
function b(x,i,d,ap){let [y,sg]=mv(x,i,d,ap),q=Q[i][d===1?x:y];let f=F[y].map((v,p)=>rot(v,q,d===-1).map((u,k)=>u-F[x][p][k]));let t=A(4,j=>rot(l[y].map(v=>v[j]),q,d===-1).map((u,k)=>sg*u-l[x][k][j]));return A(4,a=>f.reduce((s,v,p)=>s+v.reduce((u,h,k)=>u+h*G[i][p][a].reduce((r,c,j)=>r+c*t[j][k],0),0),0))}
function verify(ap){let full=A(N,()=>A(4,()=>0)),tem=A(N,()=>A(4,()=>0));let lhs=0,rhs=0,wrong=0;
for(let x=0;x<V;x++)for(let i=0;i<4;i++){let j=b(x,i,1,ap),k=b(x,i,-1,ap),[p,s]=mv(x,i,-1,ap),[q,t]=mv(x,i,1,ap),jprev=b(p,i,1,ap);
for(let a=0;a<4;a++){if(k[a]!==s*jprev[a])throw Error('point');let d=j[a]-k[a];full[x%N][a]+=d;if(!i)tem[x%N][a]+=d;lhs+=xi[x][a]*d;rhs-=(t*xi[q][a]-xi[x][a])*j[a];if(k[a]!==jprev[a])wrong++;}}
if(JSON.stringify(full)!==JSON.stringify(tem)||lhs!==rhs||!tem.flat().some(Boolean)||Boolean(wrong)!==ap)throw Error('sum/negative control');return {ap,bonds:4*V,lhs,rhs,wrong,tem};}
console.log(JSON.stringify([verify(true),verify(false)]));
