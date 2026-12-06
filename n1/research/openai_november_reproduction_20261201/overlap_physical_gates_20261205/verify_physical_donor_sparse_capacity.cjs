let checks=0; const ok=x=>{if(!x)throw Error(checks);checks++};
for(let L=2n;L<=300n;L++) {
 const tr=3n*L*L-2n*L+1n;
 ok(tr<=3n*L*L); ok(tr<4n*L*L);
 for(let r=2n;r<=8n;r++){
 const row=L-1n+L**r, excess=(L**r-1n)*row;
 ok(row>=L**r);ok(2n*excess>=L**(2n*r));
 ok((3n*L)**r*L**r*L <= 2n*excess*(3n**r)*L);
 }
}
for(let a=0n;a<=8n;a++)for(let r=0n;r<6n;r++)for(let eps=0n;eps<6n;eps++)for(let j=0n;j<20n;j++){
 const b1=Array.from({length:12},(_,i)=>2n*BigInt(i)+a);
 const b0=b1.map((x,i)=>x-(i<Number(r)?x: x/4n+eps)); 
 ok(b0.filter(x=>x<=j).length<=Number(r)+b1.filter(x=>3n*x<=4n*(eps+j)).length);
}
console.log(checks+" exact checks");