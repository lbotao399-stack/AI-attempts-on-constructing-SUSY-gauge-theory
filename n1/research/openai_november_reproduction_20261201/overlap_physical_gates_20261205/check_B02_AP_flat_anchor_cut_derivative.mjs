// Literal Wilson stencil compression of a single AP-cancelled charged cut hop.
// Each matrix stores coefficient of i; multiplying by the zero frame uses all entries / V.
let n=0;
const assert=(a,b)=>{if(a!==b)throw Error([a,b]);n++;};
const chi=[1,-1], gamma=[[0,1],[1,0]];
for(let N=4;N<=34;N+=2)for(const q of [-1,1])for(let root=0;root<N;root++){
 const T=Array.from({length:N},()=>Array(N).fill(0));
 T[root][(root+1)%N]=q; // cancelled AP sign times charged central -1 is +1
 const Tdag=T.map((r,i)=>r.map((_,j)=>-T[j][i]));
 let lap=0,diff=0;
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   lap+=-T[i][j]-Tdag[i][j]; diff+=T[i][j]-Tdag[i][j];
 }
 assert(lap,0);assert(diff,2*q);
 for(let a=0;a<2;a++)for(let b=0;b<2;b++){
   const twoV_H=chi[a]*((a===b?lap:0)+gamma[a][b]*diff);
   const twoV_signH=(chi[a]!==chi[b])?twoV_H:0; // divided difference across ±1 is 1.
   const fourV_D=chi[a]*twoV_signH;
   assert(fourV_D,2*q*gamma[a][b]);
 }
 // Explicit compressed spin block squared after restoring its i factor:
 let a=2*q*gamma[0][1], b=2*q*gamma[1][0];
 assert(-a*b,-4*q*q);
}
console.log(n+" exact AP-cancelled single-hop and compressed sign-derivative checks");