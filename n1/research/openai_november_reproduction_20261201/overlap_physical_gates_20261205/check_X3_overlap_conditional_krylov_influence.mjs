console.log(`${(() => {
let n=0;function ok(x){if(!x)throw Error("test "+n);n++;}
for(let d=1n;d<=19n;d++)for(let a=1n;a<=d;a++){
 const q=d*d-a*a;
 for(let r=1n;r<=27n;r++){
  let z=0n,c=1n;const den=4n**r*d**(2n*r+1n);
  for(let j=0n;j<=r;j++){
   z+=a*c*q**j*d**(2n*(r-j))*4n**(r-j);
   c=c*2n*(2n*j+1n)/(j+1n);
  }
  ok(z>=0n&&z<=den);
  ok((den-z)*a*d**(2n*r+1n)<=den*q**(r+1n));
 }
}
const P=65537,m=x=>((x%P)+P)%P;
function times(A,x){return A.map(row=>m(row.reduce((s,y,k)=>s+y*x[k],0)));}
for(let d=3;d<=17;d++)for(let r=2;r<=8;r++){
 const I=Array.from({length:d},(_,i)=>i),H=I.map(i=>I.map(j=>i===j?i*i+1:Math.abs(i-j)===1?i+j+2:0));
 const e=I.map(i=>+(i===2)), pow=[e];for(let i=1;i<r;i++)pow.push(times(H,pow[i-1]));
 const horner=I.map(()=>0);let y=horner;
 for(let j=r-1;j>=0;j--) y=times(H,y).map((x,i)=>m(x+(2*j*j+3)*e[i]));
 ok(y.every((v,i)=>v===m(pow.reduce((s,x,j)=>s+x[i]*(2*j*j+3),0))));
}
return n;
})()} exact identities`);
