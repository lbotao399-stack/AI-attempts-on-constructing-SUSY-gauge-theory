import assert from "node:assert/strict";
const pf = (a) => {
 if (a.length === 0) return 1n;
 let s=0n;
 for(let j=1;j<a.length;j++){
  const rows=a.filter((_,i)=>i!==0&&i!==j).map(r=>r.filter((_,k)=>k!==0&&k!==j));
  s+=(j%2?1n:-1n)*a[0][j]*pf(rows);
 }
 return s;
};
const raw=(a,b,c)=>{
 const ds=[a,b,c].map(BigInt);
 const K=Array.from({length:8},()=>Array(8).fill(0n));
 for(let i=0;i<3;i++){K[2*i][2*i+1]=ds[i];K[2*i+1][2*i]=-ds[i];}
 K[0][6]=K[1][7]=1n; K[6][0]=K[7][1]=-1n;
 return -pf(K); // fix pin orientation so marked first pair gives bc
};
let checks=0;
for(let a=-3;a<=3;a++)for(let b=-7;b<=7;b++)for(let c=-7;c<=7;c++)for(let r=-2;r<=2;r++){
 const x=raw(a,b,c);
 assert.equal(raw(a+r,b,c),x);checks++;
 assert.equal(raw(a,b+r,c)-x,BigInt(r*c));checks++;
 assert.equal(raw(a,b+r,c+r)-raw(a,b+r,c)-raw(a,b,c+r)+x,BigInt(r*r));checks++;
 assert.equal(raw(a+r,b+r,c+r)+raw(a-r,b-r,c-r)-2n*x,BigInt(2*r*r));checks++;
}
console.log(checks+" exact bordered Pfaffian derivative/second-difference fixture assertions");
