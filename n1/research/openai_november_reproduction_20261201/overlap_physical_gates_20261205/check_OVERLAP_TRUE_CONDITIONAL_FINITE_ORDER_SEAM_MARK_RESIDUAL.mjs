const P=65537n,z=0n,o=1n;const m=x=>(x%P+P)%P;
const add=(A,B)=>A.map((x,i)=>m(x+B[i]));
const sc=(k,A)=>A.map(x=>m(k*x));
const mul=(A,B)=>[m(A[0]*B[0]+A[1]*B[2]),m(A[0]*B[1]+A[1]*B[3]),m(A[2]*B[0]+A[3]*B[2]),m(A[2]*B[1]+A[3]*B[3])];
const fold=(...A)=>A.slice(1).reduce(mul,A[0]);
const sum=(...A)=>A.reduce(add,[z,z,z,z]); const I=[o,z,z,o];
let count=0;
for(let i=1n;i<36n;i++)for(let j=1n;j<29n;j++){
 let G=[o,i,z,o],A=[j,i,i-j,o],B=[i,j,i*j,i+j],C=[j-i,o,j,j*i];
 const g1=sc(-1n,fold(G,A,G)),g2=sum(sc(2n,fold(G,A,G,A,G)),sc(-1n,fold(G,B,G)));
 const g3=sum(sc(-6n,fold(G,A,G,A,G,A,G)),sc(3n,fold(G,A,G,B,G)),sc(3n,fold(G,B,G,A,G)),sc(-1n,fold(G,C,G)));
 const m0=[o,-i,z,o],m1=A,m2=B,m3=C;
 for(const X of [sum(mul(m0,g1),mul(m1,G)),sum(mul(m0,g2),sc(2n,mul(m1,g1)),mul(m2,G)),sum(mul(m0,g3),sc(3n,mul(m1,g2)),sc(3n,mul(m2,g1)),mul(m3,G))]){
  if(X.some(x=>x!==z))throw Error("ordered inverse derivatives");
  count+=4;
 }
 for(let u=-4n;u<=4n;u++)for(let step=-3n;step<=3n;step++){
 const v=u+step, poly=x=>i+j*x+(i-j)*x*x+i*j*x*x*x;
 if(poly(v)-poly(u)!==j*step+(i-j)*(v*v-u*u)+i*j*(v*v*v-u*u*u))throw Error("accepted series");
 count++;
 }
}
console.log(count+" exact ordered derivative/increment identities");