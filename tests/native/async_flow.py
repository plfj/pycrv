async def forward(source, consume):
    async for item in source:
        await consume(item)


async def normal_exit(manager, consume):
    async with manager as resource:
        result = await consume(resource)
    return result


async def select(source, accept):
    return [item async for item in source if await accept(item)]
