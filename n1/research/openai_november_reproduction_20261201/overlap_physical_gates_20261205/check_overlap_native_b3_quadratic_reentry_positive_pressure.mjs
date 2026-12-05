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
for(let x=-20n;x<=20n;x++)for(let y=-20n;y<=20n;y++)for(const e of [-1n,1n]){
 // rho=1/2; multiply Young's difference by 4.
 const d=6n*x*x+3n*y*y-(2n*x+e*y)**2n;
 if(d!==2n*(x-e*y)**2n)throw Error('native quadratic envelope');
 cases++;
}
function evalP(P,tNum,tDen,sNum,sDen,mode){
 let v=0n;
 for(const [k,c] of P){
  const t=BigInt(Math.floor(k/8)),s=BigInt(k%8);
  if(mode==='source'&&s===0n)continue;
  if(mode==='mixed'&&(s===0n||t===0n))continue;
  v+=c*tNum**t*tDen**(4n-t)*sNum**s*sDen**(4n-s);
 }
 return v;
}
for(let i=-4n;i<=4n;i++)for(let j=-4n;j<=4n;j++)for(let k=0n;k<=8n;k++){
 const A=zero();for(let l=0;l<N;l++)A[l][l]=k+BigInt(Math.floor(l/2)%2);
 const B=atom([i,0n,j,1n,0n,0n,0n,0n]); // one quaternionic block row.
 const S=vadd(atom([j,1n,i,0n,0n,0n,0n,0n]),atom([0n,0n,0n,0n,i,j,1n,k]));
 const P=pfPoly(A,B,S);
 const w=evalP(P,9n,4n,1n,1n,'source'), v=evalP(P,4n,4n,1n,1n,'source');
 if(4n*(w-v)>5n*v)throw Error('parallel source increment factor');
 const u3=evalP(P,1n,3n,1n,1n,'mixed'), u1=evalP(P,3n,3n,1n,1n,'mixed');
 if(3n*u3>u1)throw Error('quadratic detector rescaling');
 cases++;
}
console.log(cases+' exact native Young/rank-two Pf reentry inequalities');
