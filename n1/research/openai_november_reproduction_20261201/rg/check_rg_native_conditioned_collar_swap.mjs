// node check_rg_native_collar_swap.mjs
import assert from 'node:assert/strict';
const ix=n=>Array.from({length:n},(_,i)=>i);
const mat=(m,n,f)=>ix(m).map(i=>ix(n).map(j=>BigInt(f(i,j))));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v+B[i][j]));
const mul=(A,B)=>A.map(r=>ix(B[0].length).map(j=>r.reduce((s,v,k)=>s+v*B[k][j],0n)));
const subm=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
function det(A){const n=A.length;if(n===0)return 1n;return A[0].reduce((d,a,j)=>a===0n?d:d+(j%2?-a:a)*det(subm(A,ix(n).slice(1),ix(n).filter(k=>k!==j))),0n);}
function adj(A){const n=A.length;return mat(n,n,(i,j)=>((i+j)%2?-1n:1n)*det(subm(A,ix(n).filter(k=>k!==j),ix(n).filter(k=>k!==i))));}
let checks=0;
for(let seed=0;seed<300;seed++)for(let u=1;u<=2;u++)for(let v=1;v<=2;v++){
 const n=u+v+2, U=ix(u), V=ix(v).map(i=>u+2+i);
 const A=mat(n,n,(i,j)=> i===j ? 17+((seed+7*i)%5) : ((31*i+13*j+17*seed+(i+seed)*(j+3))%9)-4);
 const D=mat(u,u,(i,j)=>((23*i+17*j+11*seed)%7)-3);
 const E=mat(v,v,(i,j)=>((11*i+7*j+19*seed)%5)-2);
 const pad=(indices,M)=>mat(n,n,(i,j)=>indices.includes(i)&&indices.includes(j)?M[indices.indexOf(i)][indices.indexOf(j)]:0n);
 const A10=add(A,pad(U,D)), A01=add(A,pad(V,E)), A11=add(A10,pad(V,E));
 const d10=det(A10),d01=det(A01);
 if(d10*d01===0n)continue;
 const S=mul(mul(mul(subm(adj(A10),V,U),D),subm(adj(A01),U,V)),E), den=d10*d01;
 const Iminus=mat(v,v,(i,j)=>(i===j?den:0n)-S[i][j]);
 assert.equal(det(A11)*det(A)*den**BigInt(v),d10*d01*det(Iminus));checks++;
}
for(let n=2;n<=30;n++) {
 const p=BigInt(n); // outside probability 1/p; coordinates both determined by independent conditioned point masses
 const r=(p+1n)**2n, d=4n*p; // R=p; absolute Euler ratio (1+(2R+R²)/p)/(1+R/p)^2=(p+3)/4
 assert.equal(r+p-1n,p*(p+3n));checks++;
 assert((p+3n)*p>d);checks++;
}
for(let seed=1;seed<=100;seed++){
 const w=mat(2,2,(x,y)=>(seed+1+13*x+23*y+seed*x*y)%19 + 1);
 const f=[1n, BigInt(seed+2)], g=[3n, BigInt(seed+4)];
 let A=0n,B=0n,Ag=0n,Bg=0n, ex=0n,ey=0n,exy=0n,Z=0n;
 for(const x of ix(2))for(const y of ix(2)){
  ex+=f[x]*w[x][y];ey+=g[y]*w[x][y];exy+=f[x]*g[y]*w[x][y];Z+=w[x][y];
  for(const a of ix(2))for(const b of ix(2)){
   const ap=f[x]*g[y]*w[x][y]*w[a][b], bp=f[x]*g[y]*w[x][b]*w[a][y];
   A+=ap;B+=bp;if(x===a||y===b){Ag+=ap;Bg+=bp;}
  }
 }
 assert.equal(A,exy*Z);checks++;assert.equal(B,ex*ey);checks++;
 assert.equal(Ag,Bg);checks++;assert(Ag<=A&&Bg<=B);checks++;
}
console.log(checks+" exact checks");
