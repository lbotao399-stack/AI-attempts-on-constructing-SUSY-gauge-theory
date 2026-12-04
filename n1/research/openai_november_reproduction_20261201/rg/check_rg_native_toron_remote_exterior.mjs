// Scope: algebraic compressed resolvent and marked Schur identity only.
const p=1009, mod=x=>((x%p)+p)%p;
const inv=x=>{let a=mod(x),v=1,k=p-2;if(!a)throw Error('singular');while(k){if(k&1)v=mod(v*a);a=mod(a*a);k>>=1}return v};
const make=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mod(f(i,j))));
const id=n=>make(n,n,(i,j)=>+(i===j)), add=(a,b,s=1)=>make(a.length,a[0].length,(i,j)=>a[i][j]+s*b[i][j]),
prod=(a,b)=>make(a.length,b[0].length,(i,j)=>a[i].reduce((s,x,k)=>mod(s+x*b[k][j]),0)),
pick=(a,r,c)=>r.map(i=>c.map(j=>a[i][j]));
function gauss(a){
 const n=a.length,b=a.map((row,i)=>row.concat(id(n)[i]));let det=1;
 for(let j=0;j<n;j++){
  let k=j;while(k<n&&!b[k][j])k++;if(k===n)return null;
  if(k!==j){[b[j],b[k]]=[b[k],b[j]];det=mod(-det)}
  const t=b[j][j],q=inv(t);det=mod(det*t);b[j]=b[j].map(x=>mod(x*q));
  for(let i=0;i<n;i++)if(i!==j){const w=b[i][j];b[i]=b[i].map((x,k)=>mod(x-w*b[j][k]))}
 }
 return {d:det,g:b.map(a=>a.slice(n))};
}
let seed=722,read=()=>((seed=48271*seed%2147483647)%p), accepted=0,checks=0;
for(let trial=0;trial<400;trial++){
 const n=12,S=[3,4,7,10],a=[0,1],b=[5,8],ab=[...a,...b];
 const D=make(n,n,read),W=make(S.length,S.length,read);
 const V=make(n,n,(i,j)=>S.includes(i)&&S.includes(j)?W[S.indexOf(i)][S.indexOf(j)]:0);
 const gd=gauss(D), gp=gauss(add(D,V)); if(!gd||!gp)continue;
 const G=gd.g,F=gp.g, rect=pick(prod(prod(G,V),G),ab,ab);
 const diff=add(pick(G,ab,ab),pick(F,ab,ab),-1);
 const twice=prod(prod(prod(prod(pick(G,ab,S),W),pick(F,S,S)),W),pick(G,S,ab));
 if(JSON.stringify(diff)!==JSON.stringify(add(rect,twice,-1)))throw Error('compressed resolvent');
 checks+=16;
 const x=read(),y=read(),A=add(id(2),make(2,2,(i,j)=>x*F[a[i]][a[j]])),B=add(id(2),make(2,2,(i,j)=>y*F[b[i]][b[j]]));
 const rA=gauss(A),rB=gauss(B);if(!rA||!rB)continue;
 const S2=add(id(2),prod(prod(prod(rB.g,pick(F,b,a)),rA.g),pick(F,a,b)).map(row=>row.map(k=>mod(mod(x*y)*k))),-1);
 const X=make(n,n,(i,j)=>i===j?(a.includes(i)?x:b.includes(i)?y:0):0);
 const marked=gauss(add(add(D,V),X)),reduced=gauss(S2);if(!marked||!reduced)continue;
 if(marked.d!==mod(mod(mod(gp.d*rA.d)*rB.d)*reduced.d))throw Error('Schur normalized interaction');
 checks++;accepted++;
}
if(accepted<380)throw Error('not enough checks');
console.log({checks,accepted,p});
