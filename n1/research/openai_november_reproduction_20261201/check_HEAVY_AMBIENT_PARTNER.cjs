const A=require('node:assert/strict');
let geometry=0,sign=0,pivots=0,moments=0;
for(let N=36;N<=300;N+=3){
  for(let t of [N/3,N/3-1]) for(let shift of [0,1,2,3,N-1]) for(let s of [-1,1]){
    const map=x=>(shift+s*x+N*2)%N;
    const dist=(a,b)=>{let x=Math.abs(a-b);return Math.min(x,N-x)};
    A(dist(map(0),map(t-2))===t-2);A(dist(map(0),map(t+2))===t+2);geometry+=2;
  }
}
for(let [[a,b],[c,d],want] of [[[1,-3],[3,1],-1],[[3,-1],[1,3],1]]){
  A(a*b===-3&&c*d===3);A(Math.sign((a+c)*(b+d))===want);sign+=2;
}
for(let N=36;N<=66;N+=3){
 const check=[]; for(let i=0;i<Math.floor(N/4);i++)check.push(4*i);
 for(let x of check)for(let y of check)if(x!==y){A(Math.min(Math.abs(x-y),N-Math.abs(x-y))>=4);pivots++}
}
// At kappa=0, M_(2a,j)/M_(0,0) = B(a+1/2,j+3/2)/B(1/2,3/2).
function mm(a,j){
 let n=1n,d=1n;
 for(let i=0;i<a;i++){n*=BigInt(2*i+1);d*=BigInt(2*i+4)}
 for(let i=0;i<j;i++){n*=BigInt(2*i+3);d*=BigInt(2*(a+i)+4)}
 return [n,d];
}
for(let a=0;a<=20;a++)for(let j=0;j<=20;j++){
 let x=mm(a+1,j),y=mm(a,j+1);
 A(BigInt(2*j+3)*x[0]*y[1]===BigInt(2*a+1)*y[0]*x[1]);moments++;
}
console.log({geometry,sign,pivots,moments});