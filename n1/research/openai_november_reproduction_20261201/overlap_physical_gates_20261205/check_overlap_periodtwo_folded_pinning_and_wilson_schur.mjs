const sc=(A,s)=>A.map(r=>r.map(x=>x*s)); 
const kron=(A,B)=>Array.from({length:A.length*B.length},(_,u)=>Array.from({length:A[0].length*B[0].length},(_,v)=>A[Math.floor(u/B.length)][Math.floor(v/B[0].length)]*B[u%B.length][v%B[0].length]));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((x,v,k)=>x+v*B[k][j],0)));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const z=[[1,0],[0,-1]],x=[[0,1],[1,0]],i2=[[1,0],[0,1]],i3=[[1,0,0],[0,1,0],[0,0,1]],gg=kron(z,i2),g1=kron(x,x),g2=kron(x,z),G=sc(kron(kron(gg,z),i3),-1);
let n=0,demonstrablyNoncommuting=0;
function J(a,b,c){return [[0,-c,b],[c,0,-a],[-b,a,0]];}
for(let j=-6;j<=6;j++)for(let k=-6;k<=6;k++)for(let l=-3;l<=3;l++){
let U=J(j,k,l),V=J(k+1,l-2,j+3);if(!eq(mm(U,V),mm(V,U)))demonstrablyNoncommuting++;
let H=add(add(kron(kron(gg,i2),mm(U,U)),kron(kron(mm(gg,g1),x),U)),add(kron(kron(gg,i2),mm(V,V)),kron(kron(mm(gg,g2),x),V)));
if(!eq(mm(G,H),mm(H,G)))throw Error("folded commuting sign sectors");
n++;
}
for(let u=-20;u<=20;u++)for(let v=1;v<=20;v++){
let d=u*u+v*v,c=v*v-u*u,s=2*u*v;
if((d-c)*(3*d-c)+s*s!==4*d*(d-c))throw Error("Wilson Schur");
n++;
}
console.log(n+" exact folded/Wilson equalities, "+demonstrablyNoncommuting+" noncommuting color fixtures");
