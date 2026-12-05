const N=8, zero=()=>Array.from({length:N},()=>Array(N).fill(0n)), vadd=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j])), scale=(a,t)=>a.map(r=>r.map(x=>x*t));
const C=zero();for(let i=0;i<N;i+=2){C[i][i+1]=1n;C[i+1][i]=-1n}
const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s+x*b[k][j],0n)));
const atom=u=>{let v=C.map(r=>r.reduce((s,x,j)=>s+x*u[j],0n));return u.map((x,i)=>u.map((y,j)=>x*y+v[i]*v[j]))};
function pfPoly(A,B,D){
 const cA=mm(C,A),cB=mm(C,B),cD=mm(C,D),m=new Map();
 function recur(mask){
  if(mask===0)return new Map([[0,1n]]);
  if(m.has(mask))return m.get(mask);
  let i=0;while(!(mask&(1<<i)))i++;let sg=1n;const o=new Map();
  for(let j=i+1;j<N;j++)if(mask&(1<<j)){
   let tail=recur(mask^(1<<i)^(1<<j));for(const [k,v] of tail)for(const [w,z] of [[0,cA[i][j]],[8,cB[i][j]],[1,cD[i][j]]]) if(z)o.set(k+w,(o.get(k+w)??0n)+sg*v*z);
   sg=-sg;
  }
  m.set(mask,o);return o;
 }
 return recur((1<<N)-1);
}
let cases=0;
for(let i=-4n;i<=4n;i++)for(let j=-4n;j<=4n;j++)for(let k=0n;k<=8n;k++){
 const A=zero(),S=zero();
 for(let l=0;l<N;l++)A[l][l]=k+BigInt(Math.floor(l/2)%2); // includes accretive singular inputs.
 function cross(M,a,b,p,q){M[a][b]+=p;M[a][b+1]+=q;M[a+1][b]+=q;M[a+1][b+1]-=p;M[b][a]-=p;M[b+1][a]-=q;M[b][a+1]-=q;M[b+1][a+1]+=p}
 cross(A,0,4,i,j);cross(A,2,6,j,k);cross(A,0,6,j,i);cross(S,0,4,1n,0n);
 const R=vadd(atom([i,0n,j,1n,0n,0n,0n,0n]),atom([0n,0n,0n,0n,j,1n,k,i]));
 const Q=zero();for(let l of [0,1,4,5])Q[l][l]=1n;
 const P=pfPoly(A,R,Q),D=pfPoly(A,R,S);
 if([...P.values()].some(x=>x<0n))throw Error('negative positive-contact mixed coefficient');
 let a=0n,b=0n,n=0n;
 for(const [deg,x] of P){if(deg>=8){if(deg%8===0)a+=x;else b+=x;}}
 for(const [deg,x] of D)if(deg>=8&&deg%8===1)n+=2n*x;
 if(n*n>16n*a*b)throw Error('skew marked mixed contact bound'); // ||S||_1=4.
 cases++;
}
console.log(cases+" exact overlapping quaternionic contact and skew source fixtures");
