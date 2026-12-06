let n=0;
for(let d=1n;d<=19n;d++)
for(let c=0n;c<=d;c++)for(let x=0n;x<=d;x++)for(let y=0n;y<=d;y++){
 const actual=(c*d*d+(d-c)*x*y)*d-(c*d+(d-c)*x)*(c*d+(d-c)*y);
 const expected=c*(d-c)*(d-x)*(d-y);
 if(actual!==expected||actual<0n)throw Error([d,c,x,y]);
 n++;
}
console.log(n);
let chord=0;
for(let d=1n;d<=19n;d++)for(let r=0n;r<=d;r++)for(let y=0n;y<=d;y++)
for(let p=6n;p<=10n;p+=2n){
 if((r*d+(d-r)*y)**p < r**p*d**p+(d**p-r**p)*y**p)throw Error('chord');
 chord++;
}
if(n!==44099||chord!==8607)throw Error('replay count');
console.log({chord,total:n+chord});
