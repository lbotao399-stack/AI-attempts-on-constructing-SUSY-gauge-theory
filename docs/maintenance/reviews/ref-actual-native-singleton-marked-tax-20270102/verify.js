// Exact positive averaging and total-vs-per-site diagnostic; no native proof.
let checks=0;
for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let h=0;h<4;h++)for(let w=0;w<5;w++){
 const price=[a,b], env=[Math.max(0,a-h),Math.max(0,b-h)];
 if ((env[0]+env[1])*w>(price[0]+price[1])*w)throw Error("weighted integral");
 checks++;
}
console.log("PASS weighted finite invoice diagnostic",checks);