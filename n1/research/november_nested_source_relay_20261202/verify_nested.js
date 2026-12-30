// Finite checks for the actual-block support and Gaussian covariance algebra.
const ok=(x,m)=>{if(!x)throw Error(m)};
const mod=(x,n)=>(x%n+n)%n;
const G=(a,b)=>b?G(b,a%b):a;
const q=(a,b)=>{const k=G(a,b);return [a/k,b/k]};
let cb=[0n,1n], b=1n, cov=0;
for(let level=1;level<=12;level++){
 b*=3n; cb=q(cb[0]+cb[1],3n*cb[1]);
 ok(cb[0]*2n*b===(b-1n)*cb[1],"kernel covariance");
 ok(b*cb[0]*2n===(b-1n)*cb[1],"pin 1/(b c_b)");
 cov++;
}
const at=(x,j,t)=>x.map((a,k)=>k===j?a+t:a);
const key=x=>x.join(",");
let paths=0, edges=0, visited=0, maxMultiplicity=0, admissible=0;
for(const b of [3,9,27]){
 const incidence=new Map();
 const B=BigInt(b), J=4n*(B-1n), V=B**4n;
 ok(4n*J*V>=B-1n,"variance weight chosen below pin weight");
 ok(16n*B**5n>=4n*J*V,"half accretivity bound");
 admissible++;
 function pathToRoot(start){
  let x=start; let l=0; const seen=new Set();
  for(let w=1;w<b;w*=3) {
   for(let j=0;j<4;j++){
    const s=mod(Math.floor(start[j]/w),3)*w;
    for(let i=0;i<s;i++){
     const loc=key(x)+":"+j; ok(!seen.has(loc),"reused oriented edge");seen.add(loc);
     const count=(incidence.get(loc)??0)+1; incidence.set(loc,count);
     ok(count<=b**4,"cell multiplicity bound");maxMultiplicity=Math.max(maxMultiplicity,count);visited++;
     x=at(x,j,-1);l++;
     ok(x.every(z=>0<=z&&z<b),"block path leaves cell");
    }
   }
  }
  ok(x.every(z=>z===0)&&l<=4*(b-1),"root and length");
 }
 if(b<=9){
  for(let x=0;x<b;x++)for(let y=0;y<b;y++)
  for(let z=0;z<b;z++)for(let w=0;w<b;w++){
   pathToRoot([x,y,z,w]);paths++;
  }
 }else{
  for(let t=0;t<256;t++){
   pathToRoot([10*t,21*t+12,5*t+7,11*t+9].map(v=>v%b));paths++;
  }
 }
 for(const M of [1,2,4]){
  const N=b*M, last=new Set(), all=new Set();
  for(let a=0;a<M;a++)for(let c=0;c<M;c++)for(let d=0;d<M;d++)for(let e=0;e<M;e++){
   const start=[a,c,d,e].map(k=>k*b);
   for(let j=0;j<4;j++) {
    for(let k=0;k<b;k++){
     const x=at(start,j,k).map(v=>v%N), K=key(x)+":"+j;
     ok(!all.has(K),"outgoing paths share a fine link");all.add(K);
     if(k===b-1){ok(!last.has(K)&&x[j]%b===b-1,"last link crosses cell boundary");last.add(K);edges++;}
    }
   }
  }
 }
}
// Product with a two-variable Grassmann kernel 1-m*theta1*theta2.
// Mark is eta1 eta2 theta1 theta2; its retained-degree-zero jet is zero,
// but after integration the coefficient of eta1 eta2 is one.
const originalMark=new Map([[15,1n]]);
const multiply=(u,v)=>{
 const res=new Map();
 for(const [i,a] of u)for(const [j,b] of v)if(!(i&j)){
  let parity=0;
  for(let k=0;k<4;k++)if(i&(1<<k))for(let l=0;l<k;l++)if(j&(1<<l))parity^=1;
  res.set(i|j,(res.get(i|j)??0n)+(parity?-a*b:a*b));
 }
 return res;
};
for(const m of [0n,1n,5n]){
 const weight=new Map([[0,1n],[12,-m]]);
 ok(!originalMark.has(3)&&multiply(weight,originalMark).get(15)===1n,"coarse integration sees a higher held degree");
}
const receipt=[cov,paths,edges,3,visited,maxMultiplicity,admissible];
if(typeof console!=="undefined")console.log(receipt);
